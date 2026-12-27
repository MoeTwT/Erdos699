module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Taylor check at (0, 1) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL01_232 : Nat :=
  fastBlock! L 23500 38 0 1 232 1 0

private theorem qL01_232 : Nodes.pack (L.drop 232) 23500 38 0 1 0 = vL01_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL01_224 : Nat :=
  fastBlock! L 23500 38 0 1 224 8 vL01_232

private theorem pL01_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 38 0 1 vL01_232 = vL01_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_224 : Nodes.pack (L.drop 224) 23500 38 0 1 0 = vL01_224 :=
  Nodes.suffix (start := 224) (count := 8) qL01_232 pL01_224

private noncomputable def vL01_216 : Nat :=
  fastBlock! L 23500 38 0 1 216 8 vL01_224

private theorem pL01_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 38 0 1 vL01_224 = vL01_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_216 : Nodes.pack (L.drop 216) 23500 38 0 1 0 = vL01_216 :=
  Nodes.suffix (start := 216) (count := 8) qL01_224 pL01_216

private noncomputable def vL01_208 : Nat :=
  fastBlock! L 23500 38 0 1 208 8 vL01_216

private theorem pL01_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 38 0 1 vL01_216 = vL01_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_208 : Nodes.pack (L.drop 208) 23500 38 0 1 0 = vL01_208 :=
  Nodes.suffix (start := 208) (count := 8) qL01_216 pL01_208

private noncomputable def vL01_200 : Nat :=
  fastBlock! L 23500 38 0 1 200 8 vL01_208

private theorem pL01_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 38 0 1 vL01_208 = vL01_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_200 : Nodes.pack (L.drop 200) 23500 38 0 1 0 = vL01_200 :=
  Nodes.suffix (start := 200) (count := 8) qL01_208 pL01_200

private noncomputable def vL01_192 : Nat :=
  fastBlock! L 23500 38 0 1 192 8 vL01_200

private theorem pL01_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 38 0 1 vL01_200 = vL01_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_192 : Nodes.pack (L.drop 192) 23500 38 0 1 0 = vL01_192 :=
  Nodes.suffix (start := 192) (count := 8) qL01_200 pL01_192

private noncomputable def vL01_184 : Nat :=
  fastBlock! L 23500 38 0 1 184 8 vL01_192

private theorem pL01_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 38 0 1 vL01_192 = vL01_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_184 : Nodes.pack (L.drop 184) 23500 38 0 1 0 = vL01_184 :=
  Nodes.suffix (start := 184) (count := 8) qL01_192 pL01_184

private noncomputable def vL01_176 : Nat :=
  fastBlock! L 23500 38 0 1 176 8 vL01_184

private theorem pL01_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 38 0 1 vL01_184 = vL01_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_176 : Nodes.pack (L.drop 176) 23500 38 0 1 0 = vL01_176 :=
  Nodes.suffix (start := 176) (count := 8) qL01_184 pL01_176

private noncomputable def vL01_168 : Nat :=
  fastBlock! L 23500 38 0 1 168 8 vL01_176

private theorem pL01_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 38 0 1 vL01_176 = vL01_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_168 : Nodes.pack (L.drop 168) 23500 38 0 1 0 = vL01_168 :=
  Nodes.suffix (start := 168) (count := 8) qL01_176 pL01_168

private noncomputable def vL01_160 : Nat :=
  fastBlock! L 23500 38 0 1 160 8 vL01_168

private theorem pL01_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 38 0 1 vL01_168 = vL01_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_160 : Nodes.pack (L.drop 160) 23500 38 0 1 0 = vL01_160 :=
  Nodes.suffix (start := 160) (count := 8) qL01_168 pL01_160

private noncomputable def vL01_152 : Nat :=
  fastBlock! L 23500 38 0 1 152 8 vL01_160

private theorem pL01_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 38 0 1 vL01_160 = vL01_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_152 : Nodes.pack (L.drop 152) 23500 38 0 1 0 = vL01_152 :=
  Nodes.suffix (start := 152) (count := 8) qL01_160 pL01_152

private noncomputable def vL01_144 : Nat :=
  fastBlock! L 23500 38 0 1 144 8 vL01_152

private theorem pL01_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 38 0 1 vL01_152 = vL01_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_144 : Nodes.pack (L.drop 144) 23500 38 0 1 0 = vL01_144 :=
  Nodes.suffix (start := 144) (count := 8) qL01_152 pL01_144

private noncomputable def vL01_136 : Nat :=
  fastBlock! L 23500 38 0 1 136 8 vL01_144

private theorem pL01_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 38 0 1 vL01_144 = vL01_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_136 : Nodes.pack (L.drop 136) 23500 38 0 1 0 = vL01_136 :=
  Nodes.suffix (start := 136) (count := 8) qL01_144 pL01_136

private noncomputable def vL01_128 : Nat :=
  fastBlock! L 23500 38 0 1 128 8 vL01_136

private theorem pL01_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 38 0 1 vL01_136 = vL01_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_128 : Nodes.pack (L.drop 128) 23500 38 0 1 0 = vL01_128 :=
  Nodes.suffix (start := 128) (count := 8) qL01_136 pL01_128

private noncomputable def vL01_120 : Nat :=
  fastBlock! L 23500 38 0 1 120 8 vL01_128

private theorem pL01_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 38 0 1 vL01_128 = vL01_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_120 : Nodes.pack (L.drop 120) 23500 38 0 1 0 = vL01_120 :=
  Nodes.suffix (start := 120) (count := 8) qL01_128 pL01_120

private noncomputable def vL01_112 : Nat :=
  fastBlock! L 23500 38 0 1 112 8 vL01_120

private theorem pL01_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 38 0 1 vL01_120 = vL01_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_112 : Nodes.pack (L.drop 112) 23500 38 0 1 0 = vL01_112 :=
  Nodes.suffix (start := 112) (count := 8) qL01_120 pL01_112

private noncomputable def vL01_104 : Nat :=
  fastBlock! L 23500 38 0 1 104 8 vL01_112

private theorem pL01_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 38 0 1 vL01_112 = vL01_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_104 : Nodes.pack (L.drop 104) 23500 38 0 1 0 = vL01_104 :=
  Nodes.suffix (start := 104) (count := 8) qL01_112 pL01_104

private noncomputable def vL01_96 : Nat :=
  fastBlock! L 23500 38 0 1 96 8 vL01_104

private theorem pL01_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 38 0 1 vL01_104 = vL01_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_96 : Nodes.pack (L.drop 96) 23500 38 0 1 0 = vL01_96 :=
  Nodes.suffix (start := 96) (count := 8) qL01_104 pL01_96

private noncomputable def vL01_88 : Nat :=
  fastBlock! L 23500 38 0 1 88 8 vL01_96

private theorem pL01_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 38 0 1 vL01_96 = vL01_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_88 : Nodes.pack (L.drop 88) 23500 38 0 1 0 = vL01_88 :=
  Nodes.suffix (start := 88) (count := 8) qL01_96 pL01_88

private noncomputable def vL01_80 : Nat :=
  fastBlock! L 23500 38 0 1 80 8 vL01_88

private theorem pL01_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 38 0 1 vL01_88 = vL01_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_80 : Nodes.pack (L.drop 80) 23500 38 0 1 0 = vL01_80 :=
  Nodes.suffix (start := 80) (count := 8) qL01_88 pL01_80

private noncomputable def vL01_72 : Nat :=
  fastBlock! L 23500 38 0 1 72 8 vL01_80

private theorem pL01_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 38 0 1 vL01_80 = vL01_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_72 : Nodes.pack (L.drop 72) 23500 38 0 1 0 = vL01_72 :=
  Nodes.suffix (start := 72) (count := 8) qL01_80 pL01_72

private noncomputable def vL01_64 : Nat :=
  fastBlock! L 23500 38 0 1 64 8 vL01_72

private theorem pL01_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 38 0 1 vL01_72 = vL01_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_64 : Nodes.pack (L.drop 64) 23500 38 0 1 0 = vL01_64 :=
  Nodes.suffix (start := 64) (count := 8) qL01_72 pL01_64

private noncomputable def vL01_56 : Nat :=
  fastBlock! L 23500 38 0 1 56 8 vL01_64

private theorem pL01_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 38 0 1 vL01_64 = vL01_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_56 : Nodes.pack (L.drop 56) 23500 38 0 1 0 = vL01_56 :=
  Nodes.suffix (start := 56) (count := 8) qL01_64 pL01_56

private noncomputable def vL01_48 : Nat :=
  fastBlock! L 23500 38 0 1 48 8 vL01_56

private theorem pL01_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 38 0 1 vL01_56 = vL01_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_48 : Nodes.pack (L.drop 48) 23500 38 0 1 0 = vL01_48 :=
  Nodes.suffix (start := 48) (count := 8) qL01_56 pL01_48

private noncomputable def vL01_40 : Nat :=
  fastBlock! L 23500 38 0 1 40 8 vL01_48

private theorem pL01_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 38 0 1 vL01_48 = vL01_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_40 : Nodes.pack (L.drop 40) 23500 38 0 1 0 = vL01_40 :=
  Nodes.suffix (start := 40) (count := 8) qL01_48 pL01_40

private noncomputable def vL01_32 : Nat :=
  fastBlock! L 23500 38 0 1 32 8 vL01_40

private theorem pL01_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 38 0 1 vL01_40 = vL01_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_32 : Nodes.pack (L.drop 32) 23500 38 0 1 0 = vL01_32 :=
  Nodes.suffix (start := 32) (count := 8) qL01_40 pL01_32

private noncomputable def vL01_24 : Nat :=
  fastBlock! L 23500 38 0 1 24 8 vL01_32

private theorem pL01_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 38 0 1 vL01_32 = vL01_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_24 : Nodes.pack (L.drop 24) 23500 38 0 1 0 = vL01_24 :=
  Nodes.suffix (start := 24) (count := 8) qL01_32 pL01_24

private noncomputable def vL01_16 : Nat :=
  fastBlock! L 23500 38 0 1 16 8 vL01_24

private theorem pL01_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 38 0 1 vL01_24 = vL01_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_16 : Nodes.pack (L.drop 16) 23500 38 0 1 0 = vL01_16 :=
  Nodes.suffix (start := 16) (count := 8) qL01_24 pL01_16

private noncomputable def vL01_8 : Nat :=
  fastBlock! L 23500 38 0 1 8 8 vL01_16

private theorem pL01_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 38 0 1 vL01_16 = vL01_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_8 : Nodes.pack (L.drop 8) 23500 38 0 1 0 = vL01_8 :=
  Nodes.suffix (start := 8) (count := 8) qL01_16 pL01_8

private noncomputable def vL01_0 : Nat :=
  fastBlock! L 23500 38 0 1 0 8 vL01_8

private theorem pL01_0 :
    Nodes.pack (L.take 8) 23500 38 0 1 vL01_8 = vL01_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL01_0 : Nodes.pack L 23500 38 0 1 0 = vL01_0 :=
  Nodes.first (count := 8) qL01_8 pL01_0

private noncomputable def vR01_232 : Nat :=
  fastBlock! R 23500 38 0 1 232 1 0

private theorem qR01_232 : Nodes.pack (R.drop 232) 23500 38 0 1 0 = vR01_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR01_224 : Nat :=
  fastBlock! R 23500 38 0 1 224 8 vR01_232

private theorem pR01_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 38 0 1 vR01_232 = vR01_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_224 : Nodes.pack (R.drop 224) 23500 38 0 1 0 = vR01_224 :=
  Nodes.suffix (start := 224) (count := 8) qR01_232 pR01_224

private noncomputable def vR01_216 : Nat :=
  fastBlock! R 23500 38 0 1 216 8 vR01_224

private theorem pR01_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 38 0 1 vR01_224 = vR01_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_216 : Nodes.pack (R.drop 216) 23500 38 0 1 0 = vR01_216 :=
  Nodes.suffix (start := 216) (count := 8) qR01_224 pR01_216

private noncomputable def vR01_208 : Nat :=
  fastBlock! R 23500 38 0 1 208 8 vR01_216

private theorem pR01_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 38 0 1 vR01_216 = vR01_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_208 : Nodes.pack (R.drop 208) 23500 38 0 1 0 = vR01_208 :=
  Nodes.suffix (start := 208) (count := 8) qR01_216 pR01_208

private noncomputable def vR01_200 : Nat :=
  fastBlock! R 23500 38 0 1 200 8 vR01_208

private theorem pR01_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 38 0 1 vR01_208 = vR01_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_200 : Nodes.pack (R.drop 200) 23500 38 0 1 0 = vR01_200 :=
  Nodes.suffix (start := 200) (count := 8) qR01_208 pR01_200

private noncomputable def vR01_192 : Nat :=
  fastBlock! R 23500 38 0 1 192 8 vR01_200

private theorem pR01_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 38 0 1 vR01_200 = vR01_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_192 : Nodes.pack (R.drop 192) 23500 38 0 1 0 = vR01_192 :=
  Nodes.suffix (start := 192) (count := 8) qR01_200 pR01_192

private noncomputable def vR01_184 : Nat :=
  fastBlock! R 23500 38 0 1 184 8 vR01_192

private theorem pR01_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 38 0 1 vR01_192 = vR01_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_184 : Nodes.pack (R.drop 184) 23500 38 0 1 0 = vR01_184 :=
  Nodes.suffix (start := 184) (count := 8) qR01_192 pR01_184

private noncomputable def vR01_176 : Nat :=
  fastBlock! R 23500 38 0 1 176 8 vR01_184

private theorem pR01_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 38 0 1 vR01_184 = vR01_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_176 : Nodes.pack (R.drop 176) 23500 38 0 1 0 = vR01_176 :=
  Nodes.suffix (start := 176) (count := 8) qR01_184 pR01_176

private noncomputable def vR01_168 : Nat :=
  fastBlock! R 23500 38 0 1 168 8 vR01_176

private theorem pR01_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 38 0 1 vR01_176 = vR01_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_168 : Nodes.pack (R.drop 168) 23500 38 0 1 0 = vR01_168 :=
  Nodes.suffix (start := 168) (count := 8) qR01_176 pR01_168

private noncomputable def vR01_160 : Nat :=
  fastBlock! R 23500 38 0 1 160 8 vR01_168

private theorem pR01_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 38 0 1 vR01_168 = vR01_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_160 : Nodes.pack (R.drop 160) 23500 38 0 1 0 = vR01_160 :=
  Nodes.suffix (start := 160) (count := 8) qR01_168 pR01_160

private noncomputable def vR01_152 : Nat :=
  fastBlock! R 23500 38 0 1 152 8 vR01_160

private theorem pR01_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 38 0 1 vR01_160 = vR01_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_152 : Nodes.pack (R.drop 152) 23500 38 0 1 0 = vR01_152 :=
  Nodes.suffix (start := 152) (count := 8) qR01_160 pR01_152

private noncomputable def vR01_144 : Nat :=
  fastBlock! R 23500 38 0 1 144 8 vR01_152

private theorem pR01_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 38 0 1 vR01_152 = vR01_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_144 : Nodes.pack (R.drop 144) 23500 38 0 1 0 = vR01_144 :=
  Nodes.suffix (start := 144) (count := 8) qR01_152 pR01_144

private noncomputable def vR01_136 : Nat :=
  fastBlock! R 23500 38 0 1 136 8 vR01_144

private theorem pR01_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 38 0 1 vR01_144 = vR01_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_136 : Nodes.pack (R.drop 136) 23500 38 0 1 0 = vR01_136 :=
  Nodes.suffix (start := 136) (count := 8) qR01_144 pR01_136

private noncomputable def vR01_128 : Nat :=
  fastBlock! R 23500 38 0 1 128 8 vR01_136

private theorem pR01_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 38 0 1 vR01_136 = vR01_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_128 : Nodes.pack (R.drop 128) 23500 38 0 1 0 = vR01_128 :=
  Nodes.suffix (start := 128) (count := 8) qR01_136 pR01_128

private noncomputable def vR01_120 : Nat :=
  fastBlock! R 23500 38 0 1 120 8 vR01_128

private theorem pR01_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 38 0 1 vR01_128 = vR01_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_120 : Nodes.pack (R.drop 120) 23500 38 0 1 0 = vR01_120 :=
  Nodes.suffix (start := 120) (count := 8) qR01_128 pR01_120

private noncomputable def vR01_112 : Nat :=
  fastBlock! R 23500 38 0 1 112 8 vR01_120

private theorem pR01_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 38 0 1 vR01_120 = vR01_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_112 : Nodes.pack (R.drop 112) 23500 38 0 1 0 = vR01_112 :=
  Nodes.suffix (start := 112) (count := 8) qR01_120 pR01_112

private noncomputable def vR01_104 : Nat :=
  fastBlock! R 23500 38 0 1 104 8 vR01_112

private theorem pR01_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 38 0 1 vR01_112 = vR01_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_104 : Nodes.pack (R.drop 104) 23500 38 0 1 0 = vR01_104 :=
  Nodes.suffix (start := 104) (count := 8) qR01_112 pR01_104

private noncomputable def vR01_96 : Nat :=
  fastBlock! R 23500 38 0 1 96 8 vR01_104

private theorem pR01_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 38 0 1 vR01_104 = vR01_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_96 : Nodes.pack (R.drop 96) 23500 38 0 1 0 = vR01_96 :=
  Nodes.suffix (start := 96) (count := 8) qR01_104 pR01_96

private noncomputable def vR01_88 : Nat :=
  fastBlock! R 23500 38 0 1 88 8 vR01_96

private theorem pR01_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 38 0 1 vR01_96 = vR01_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_88 : Nodes.pack (R.drop 88) 23500 38 0 1 0 = vR01_88 :=
  Nodes.suffix (start := 88) (count := 8) qR01_96 pR01_88

private noncomputable def vR01_80 : Nat :=
  fastBlock! R 23500 38 0 1 80 8 vR01_88

private theorem pR01_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 38 0 1 vR01_88 = vR01_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_80 : Nodes.pack (R.drop 80) 23500 38 0 1 0 = vR01_80 :=
  Nodes.suffix (start := 80) (count := 8) qR01_88 pR01_80

private noncomputable def vR01_72 : Nat :=
  fastBlock! R 23500 38 0 1 72 8 vR01_80

private theorem pR01_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 38 0 1 vR01_80 = vR01_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_72 : Nodes.pack (R.drop 72) 23500 38 0 1 0 = vR01_72 :=
  Nodes.suffix (start := 72) (count := 8) qR01_80 pR01_72

private noncomputable def vR01_64 : Nat :=
  fastBlock! R 23500 38 0 1 64 8 vR01_72

private theorem pR01_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 38 0 1 vR01_72 = vR01_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_64 : Nodes.pack (R.drop 64) 23500 38 0 1 0 = vR01_64 :=
  Nodes.suffix (start := 64) (count := 8) qR01_72 pR01_64

private noncomputable def vR01_56 : Nat :=
  fastBlock! R 23500 38 0 1 56 8 vR01_64

private theorem pR01_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 38 0 1 vR01_64 = vR01_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_56 : Nodes.pack (R.drop 56) 23500 38 0 1 0 = vR01_56 :=
  Nodes.suffix (start := 56) (count := 8) qR01_64 pR01_56

private noncomputable def vR01_48 : Nat :=
  fastBlock! R 23500 38 0 1 48 8 vR01_56

private theorem pR01_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 38 0 1 vR01_56 = vR01_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_48 : Nodes.pack (R.drop 48) 23500 38 0 1 0 = vR01_48 :=
  Nodes.suffix (start := 48) (count := 8) qR01_56 pR01_48

private noncomputable def vR01_40 : Nat :=
  fastBlock! R 23500 38 0 1 40 8 vR01_48

private theorem pR01_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 38 0 1 vR01_48 = vR01_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_40 : Nodes.pack (R.drop 40) 23500 38 0 1 0 = vR01_40 :=
  Nodes.suffix (start := 40) (count := 8) qR01_48 pR01_40

private noncomputable def vR01_32 : Nat :=
  fastBlock! R 23500 38 0 1 32 8 vR01_40

private theorem pR01_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 38 0 1 vR01_40 = vR01_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_32 : Nodes.pack (R.drop 32) 23500 38 0 1 0 = vR01_32 :=
  Nodes.suffix (start := 32) (count := 8) qR01_40 pR01_32

private noncomputable def vR01_24 : Nat :=
  fastBlock! R 23500 38 0 1 24 8 vR01_32

private theorem pR01_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 38 0 1 vR01_32 = vR01_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_24 : Nodes.pack (R.drop 24) 23500 38 0 1 0 = vR01_24 :=
  Nodes.suffix (start := 24) (count := 8) qR01_32 pR01_24

private noncomputable def vR01_16 : Nat :=
  fastBlock! R 23500 38 0 1 16 8 vR01_24

private theorem pR01_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 38 0 1 vR01_24 = vR01_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_16 : Nodes.pack (R.drop 16) 23500 38 0 1 0 = vR01_16 :=
  Nodes.suffix (start := 16) (count := 8) qR01_24 pR01_16

private noncomputable def vR01_8 : Nat :=
  fastBlock! R 23500 38 0 1 8 8 vR01_16

private theorem pR01_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 38 0 1 vR01_16 = vR01_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_8 : Nodes.pack (R.drop 8) 23500 38 0 1 0 = vR01_8 :=
  Nodes.suffix (start := 8) (count := 8) qR01_16 pR01_8

private noncomputable def vR01_0 : Nat :=
  fastBlock! R 23500 38 0 1 0 8 vR01_8

private theorem pR01_0 :
    Nodes.pack (R.take 8) 23500 38 0 1 vR01_8 = vR01_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR01_0 : Nodes.pack R 23500 38 0 1 0 = vR01_0 :=
  Nodes.first (count := 8) qR01_8 pR01_0

theorem verifyA01 : Nodes.widePack L 23500 38 0 1 0 = Nodes.widePack R 23500 38 0 1 0 := by
  exact (Nodes.widePack_eq L 23500 38 0 1 0).trans
    (qL01_0.trans ((show vL01_0 = vR01_0 from rfl).trans
      (qR01_0.symm.trans (Nodes.widePack_eq R 23500 38 0 1 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
