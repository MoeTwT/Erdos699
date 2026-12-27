module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Smaller Taylor checks for first coordinate 0, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL03_232 : Nat :=
  fastBlock! L 23500 25 0 3 232 1 0

private theorem qL03_232 : Nodes.pack (L.drop 232) 23500 25 0 3 0 = vL03_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL03_224 : Nat :=
  fastBlock! L 23500 25 0 3 224 8 vL03_232

private theorem pL03_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 25 0 3 vL03_232 = vL03_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_224 : Nodes.pack (L.drop 224) 23500 25 0 3 0 = vL03_224 :=
  Nodes.suffix (start := 224) (count := 8) qL03_232 pL03_224

private noncomputable def vL03_216 : Nat :=
  fastBlock! L 23500 25 0 3 216 8 vL03_224

private theorem pL03_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 25 0 3 vL03_224 = vL03_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_216 : Nodes.pack (L.drop 216) 23500 25 0 3 0 = vL03_216 :=
  Nodes.suffix (start := 216) (count := 8) qL03_224 pL03_216

private noncomputable def vL03_208 : Nat :=
  fastBlock! L 23500 25 0 3 208 8 vL03_216

private theorem pL03_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 25 0 3 vL03_216 = vL03_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_208 : Nodes.pack (L.drop 208) 23500 25 0 3 0 = vL03_208 :=
  Nodes.suffix (start := 208) (count := 8) qL03_216 pL03_208

private noncomputable def vL03_200 : Nat :=
  fastBlock! L 23500 25 0 3 200 8 vL03_208

private theorem pL03_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 25 0 3 vL03_208 = vL03_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_200 : Nodes.pack (L.drop 200) 23500 25 0 3 0 = vL03_200 :=
  Nodes.suffix (start := 200) (count := 8) qL03_208 pL03_200

private noncomputable def vL03_192 : Nat :=
  fastBlock! L 23500 25 0 3 192 8 vL03_200

private theorem pL03_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 25 0 3 vL03_200 = vL03_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_192 : Nodes.pack (L.drop 192) 23500 25 0 3 0 = vL03_192 :=
  Nodes.suffix (start := 192) (count := 8) qL03_200 pL03_192

private noncomputable def vL03_184 : Nat :=
  fastBlock! L 23500 25 0 3 184 8 vL03_192

private theorem pL03_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 25 0 3 vL03_192 = vL03_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_184 : Nodes.pack (L.drop 184) 23500 25 0 3 0 = vL03_184 :=
  Nodes.suffix (start := 184) (count := 8) qL03_192 pL03_184

private noncomputable def vL03_176 : Nat :=
  fastBlock! L 23500 25 0 3 176 8 vL03_184

private theorem pL03_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 25 0 3 vL03_184 = vL03_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_176 : Nodes.pack (L.drop 176) 23500 25 0 3 0 = vL03_176 :=
  Nodes.suffix (start := 176) (count := 8) qL03_184 pL03_176

private noncomputable def vL03_168 : Nat :=
  fastBlock! L 23500 25 0 3 168 8 vL03_176

private theorem pL03_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 25 0 3 vL03_176 = vL03_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_168 : Nodes.pack (L.drop 168) 23500 25 0 3 0 = vL03_168 :=
  Nodes.suffix (start := 168) (count := 8) qL03_176 pL03_168

private noncomputable def vL03_160 : Nat :=
  fastBlock! L 23500 25 0 3 160 8 vL03_168

private theorem pL03_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 25 0 3 vL03_168 = vL03_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_160 : Nodes.pack (L.drop 160) 23500 25 0 3 0 = vL03_160 :=
  Nodes.suffix (start := 160) (count := 8) qL03_168 pL03_160

private noncomputable def vL03_152 : Nat :=
  fastBlock! L 23500 25 0 3 152 8 vL03_160

private theorem pL03_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 25 0 3 vL03_160 = vL03_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_152 : Nodes.pack (L.drop 152) 23500 25 0 3 0 = vL03_152 :=
  Nodes.suffix (start := 152) (count := 8) qL03_160 pL03_152

private noncomputable def vL03_144 : Nat :=
  fastBlock! L 23500 25 0 3 144 8 vL03_152

private theorem pL03_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 25 0 3 vL03_152 = vL03_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_144 : Nodes.pack (L.drop 144) 23500 25 0 3 0 = vL03_144 :=
  Nodes.suffix (start := 144) (count := 8) qL03_152 pL03_144

private noncomputable def vL03_136 : Nat :=
  fastBlock! L 23500 25 0 3 136 8 vL03_144

private theorem pL03_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 25 0 3 vL03_144 = vL03_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_136 : Nodes.pack (L.drop 136) 23500 25 0 3 0 = vL03_136 :=
  Nodes.suffix (start := 136) (count := 8) qL03_144 pL03_136

private noncomputable def vL03_128 : Nat :=
  fastBlock! L 23500 25 0 3 128 8 vL03_136

private theorem pL03_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 25 0 3 vL03_136 = vL03_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_128 : Nodes.pack (L.drop 128) 23500 25 0 3 0 = vL03_128 :=
  Nodes.suffix (start := 128) (count := 8) qL03_136 pL03_128

private noncomputable def vL03_120 : Nat :=
  fastBlock! L 23500 25 0 3 120 8 vL03_128

private theorem pL03_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 25 0 3 vL03_128 = vL03_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_120 : Nodes.pack (L.drop 120) 23500 25 0 3 0 = vL03_120 :=
  Nodes.suffix (start := 120) (count := 8) qL03_128 pL03_120

private noncomputable def vL03_112 : Nat :=
  fastBlock! L 23500 25 0 3 112 8 vL03_120

private theorem pL03_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 25 0 3 vL03_120 = vL03_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_112 : Nodes.pack (L.drop 112) 23500 25 0 3 0 = vL03_112 :=
  Nodes.suffix (start := 112) (count := 8) qL03_120 pL03_112

private noncomputable def vL03_104 : Nat :=
  fastBlock! L 23500 25 0 3 104 8 vL03_112

private theorem pL03_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 25 0 3 vL03_112 = vL03_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_104 : Nodes.pack (L.drop 104) 23500 25 0 3 0 = vL03_104 :=
  Nodes.suffix (start := 104) (count := 8) qL03_112 pL03_104

private noncomputable def vL03_96 : Nat :=
  fastBlock! L 23500 25 0 3 96 8 vL03_104

private theorem pL03_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 25 0 3 vL03_104 = vL03_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_96 : Nodes.pack (L.drop 96) 23500 25 0 3 0 = vL03_96 :=
  Nodes.suffix (start := 96) (count := 8) qL03_104 pL03_96

private noncomputable def vL03_88 : Nat :=
  fastBlock! L 23500 25 0 3 88 8 vL03_96

private theorem pL03_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 25 0 3 vL03_96 = vL03_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_88 : Nodes.pack (L.drop 88) 23500 25 0 3 0 = vL03_88 :=
  Nodes.suffix (start := 88) (count := 8) qL03_96 pL03_88

private noncomputable def vL03_80 : Nat :=
  fastBlock! L 23500 25 0 3 80 8 vL03_88

private theorem pL03_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 25 0 3 vL03_88 = vL03_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_80 : Nodes.pack (L.drop 80) 23500 25 0 3 0 = vL03_80 :=
  Nodes.suffix (start := 80) (count := 8) qL03_88 pL03_80

private noncomputable def vL03_72 : Nat :=
  fastBlock! L 23500 25 0 3 72 8 vL03_80

private theorem pL03_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 25 0 3 vL03_80 = vL03_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_72 : Nodes.pack (L.drop 72) 23500 25 0 3 0 = vL03_72 :=
  Nodes.suffix (start := 72) (count := 8) qL03_80 pL03_72

private noncomputable def vL03_64 : Nat :=
  fastBlock! L 23500 25 0 3 64 8 vL03_72

private theorem pL03_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 25 0 3 vL03_72 = vL03_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_64 : Nodes.pack (L.drop 64) 23500 25 0 3 0 = vL03_64 :=
  Nodes.suffix (start := 64) (count := 8) qL03_72 pL03_64

private noncomputable def vL03_56 : Nat :=
  fastBlock! L 23500 25 0 3 56 8 vL03_64

private theorem pL03_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 25 0 3 vL03_64 = vL03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_56 : Nodes.pack (L.drop 56) 23500 25 0 3 0 = vL03_56 :=
  Nodes.suffix (start := 56) (count := 8) qL03_64 pL03_56

private noncomputable def vL03_48 : Nat :=
  fastBlock! L 23500 25 0 3 48 8 vL03_56

private theorem pL03_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 25 0 3 vL03_56 = vL03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_48 : Nodes.pack (L.drop 48) 23500 25 0 3 0 = vL03_48 :=
  Nodes.suffix (start := 48) (count := 8) qL03_56 pL03_48

private noncomputable def vL03_40 : Nat :=
  fastBlock! L 23500 25 0 3 40 8 vL03_48

private theorem pL03_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 25 0 3 vL03_48 = vL03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_40 : Nodes.pack (L.drop 40) 23500 25 0 3 0 = vL03_40 :=
  Nodes.suffix (start := 40) (count := 8) qL03_48 pL03_40

private noncomputable def vL03_32 : Nat :=
  fastBlock! L 23500 25 0 3 32 8 vL03_40

private theorem pL03_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 25 0 3 vL03_40 = vL03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_32 : Nodes.pack (L.drop 32) 23500 25 0 3 0 = vL03_32 :=
  Nodes.suffix (start := 32) (count := 8) qL03_40 pL03_32

private noncomputable def vL03_24 : Nat :=
  fastBlock! L 23500 25 0 3 24 8 vL03_32

private theorem pL03_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 25 0 3 vL03_32 = vL03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_24 : Nodes.pack (L.drop 24) 23500 25 0 3 0 = vL03_24 :=
  Nodes.suffix (start := 24) (count := 8) qL03_32 pL03_24

private noncomputable def vL03_16 : Nat :=
  fastBlock! L 23500 25 0 3 16 8 vL03_24

private theorem pL03_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 25 0 3 vL03_24 = vL03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_16 : Nodes.pack (L.drop 16) 23500 25 0 3 0 = vL03_16 :=
  Nodes.suffix (start := 16) (count := 8) qL03_24 pL03_16

private noncomputable def vL03_8 : Nat :=
  fastBlock! L 23500 25 0 3 8 8 vL03_16

private theorem pL03_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 25 0 3 vL03_16 = vL03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_8 : Nodes.pack (L.drop 8) 23500 25 0 3 0 = vL03_8 :=
  Nodes.suffix (start := 8) (count := 8) qL03_16 pL03_8

private noncomputable def vL03_0 : Nat :=
  fastBlock! L 23500 25 0 3 0 8 vL03_8

private theorem pL03_0 :
    Nodes.pack (L.take 8) 23500 25 0 3 vL03_8 = vL03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_0 : Nodes.pack L 23500 25 0 3 0 = vL03_0 :=
  Nodes.first (count := 8) qL03_8 pL03_0

private noncomputable def vR03_232 : Nat :=
  fastBlock! R 23500 25 0 3 232 1 0

private theorem qR03_232 : Nodes.pack (R.drop 232) 23500 25 0 3 0 = vR03_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR03_224 : Nat :=
  fastBlock! R 23500 25 0 3 224 8 vR03_232

private theorem pR03_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 25 0 3 vR03_232 = vR03_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_224 : Nodes.pack (R.drop 224) 23500 25 0 3 0 = vR03_224 :=
  Nodes.suffix (start := 224) (count := 8) qR03_232 pR03_224

private noncomputable def vR03_216 : Nat :=
  fastBlock! R 23500 25 0 3 216 8 vR03_224

private theorem pR03_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 25 0 3 vR03_224 = vR03_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_216 : Nodes.pack (R.drop 216) 23500 25 0 3 0 = vR03_216 :=
  Nodes.suffix (start := 216) (count := 8) qR03_224 pR03_216

private noncomputable def vR03_208 : Nat :=
  fastBlock! R 23500 25 0 3 208 8 vR03_216

private theorem pR03_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 25 0 3 vR03_216 = vR03_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_208 : Nodes.pack (R.drop 208) 23500 25 0 3 0 = vR03_208 :=
  Nodes.suffix (start := 208) (count := 8) qR03_216 pR03_208

private noncomputable def vR03_200 : Nat :=
  fastBlock! R 23500 25 0 3 200 8 vR03_208

private theorem pR03_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 25 0 3 vR03_208 = vR03_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_200 : Nodes.pack (R.drop 200) 23500 25 0 3 0 = vR03_200 :=
  Nodes.suffix (start := 200) (count := 8) qR03_208 pR03_200

private noncomputable def vR03_192 : Nat :=
  fastBlock! R 23500 25 0 3 192 8 vR03_200

private theorem pR03_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 25 0 3 vR03_200 = vR03_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_192 : Nodes.pack (R.drop 192) 23500 25 0 3 0 = vR03_192 :=
  Nodes.suffix (start := 192) (count := 8) qR03_200 pR03_192

private noncomputable def vR03_184 : Nat :=
  fastBlock! R 23500 25 0 3 184 8 vR03_192

private theorem pR03_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 25 0 3 vR03_192 = vR03_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_184 : Nodes.pack (R.drop 184) 23500 25 0 3 0 = vR03_184 :=
  Nodes.suffix (start := 184) (count := 8) qR03_192 pR03_184

private noncomputable def vR03_176 : Nat :=
  fastBlock! R 23500 25 0 3 176 8 vR03_184

private theorem pR03_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 25 0 3 vR03_184 = vR03_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_176 : Nodes.pack (R.drop 176) 23500 25 0 3 0 = vR03_176 :=
  Nodes.suffix (start := 176) (count := 8) qR03_184 pR03_176

private noncomputable def vR03_168 : Nat :=
  fastBlock! R 23500 25 0 3 168 8 vR03_176

private theorem pR03_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 25 0 3 vR03_176 = vR03_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_168 : Nodes.pack (R.drop 168) 23500 25 0 3 0 = vR03_168 :=
  Nodes.suffix (start := 168) (count := 8) qR03_176 pR03_168

private noncomputable def vR03_160 : Nat :=
  fastBlock! R 23500 25 0 3 160 8 vR03_168

private theorem pR03_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 25 0 3 vR03_168 = vR03_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_160 : Nodes.pack (R.drop 160) 23500 25 0 3 0 = vR03_160 :=
  Nodes.suffix (start := 160) (count := 8) qR03_168 pR03_160

private noncomputable def vR03_152 : Nat :=
  fastBlock! R 23500 25 0 3 152 8 vR03_160

private theorem pR03_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 25 0 3 vR03_160 = vR03_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_152 : Nodes.pack (R.drop 152) 23500 25 0 3 0 = vR03_152 :=
  Nodes.suffix (start := 152) (count := 8) qR03_160 pR03_152

private noncomputable def vR03_144 : Nat :=
  fastBlock! R 23500 25 0 3 144 8 vR03_152

private theorem pR03_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 25 0 3 vR03_152 = vR03_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_144 : Nodes.pack (R.drop 144) 23500 25 0 3 0 = vR03_144 :=
  Nodes.suffix (start := 144) (count := 8) qR03_152 pR03_144

private noncomputable def vR03_136 : Nat :=
  fastBlock! R 23500 25 0 3 136 8 vR03_144

private theorem pR03_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 25 0 3 vR03_144 = vR03_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_136 : Nodes.pack (R.drop 136) 23500 25 0 3 0 = vR03_136 :=
  Nodes.suffix (start := 136) (count := 8) qR03_144 pR03_136

private noncomputable def vR03_128 : Nat :=
  fastBlock! R 23500 25 0 3 128 8 vR03_136

private theorem pR03_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 25 0 3 vR03_136 = vR03_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_128 : Nodes.pack (R.drop 128) 23500 25 0 3 0 = vR03_128 :=
  Nodes.suffix (start := 128) (count := 8) qR03_136 pR03_128

private noncomputable def vR03_120 : Nat :=
  fastBlock! R 23500 25 0 3 120 8 vR03_128

private theorem pR03_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 25 0 3 vR03_128 = vR03_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_120 : Nodes.pack (R.drop 120) 23500 25 0 3 0 = vR03_120 :=
  Nodes.suffix (start := 120) (count := 8) qR03_128 pR03_120

private noncomputable def vR03_112 : Nat :=
  fastBlock! R 23500 25 0 3 112 8 vR03_120

private theorem pR03_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 25 0 3 vR03_120 = vR03_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_112 : Nodes.pack (R.drop 112) 23500 25 0 3 0 = vR03_112 :=
  Nodes.suffix (start := 112) (count := 8) qR03_120 pR03_112

private noncomputable def vR03_104 : Nat :=
  fastBlock! R 23500 25 0 3 104 8 vR03_112

private theorem pR03_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 25 0 3 vR03_112 = vR03_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_104 : Nodes.pack (R.drop 104) 23500 25 0 3 0 = vR03_104 :=
  Nodes.suffix (start := 104) (count := 8) qR03_112 pR03_104

private noncomputable def vR03_96 : Nat :=
  fastBlock! R 23500 25 0 3 96 8 vR03_104

private theorem pR03_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 25 0 3 vR03_104 = vR03_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_96 : Nodes.pack (R.drop 96) 23500 25 0 3 0 = vR03_96 :=
  Nodes.suffix (start := 96) (count := 8) qR03_104 pR03_96

private noncomputable def vR03_88 : Nat :=
  fastBlock! R 23500 25 0 3 88 8 vR03_96

private theorem pR03_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 25 0 3 vR03_96 = vR03_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_88 : Nodes.pack (R.drop 88) 23500 25 0 3 0 = vR03_88 :=
  Nodes.suffix (start := 88) (count := 8) qR03_96 pR03_88

private noncomputable def vR03_80 : Nat :=
  fastBlock! R 23500 25 0 3 80 8 vR03_88

private theorem pR03_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 25 0 3 vR03_88 = vR03_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_80 : Nodes.pack (R.drop 80) 23500 25 0 3 0 = vR03_80 :=
  Nodes.suffix (start := 80) (count := 8) qR03_88 pR03_80

private noncomputable def vR03_72 : Nat :=
  fastBlock! R 23500 25 0 3 72 8 vR03_80

private theorem pR03_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 25 0 3 vR03_80 = vR03_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_72 : Nodes.pack (R.drop 72) 23500 25 0 3 0 = vR03_72 :=
  Nodes.suffix (start := 72) (count := 8) qR03_80 pR03_72

private noncomputable def vR03_64 : Nat :=
  fastBlock! R 23500 25 0 3 64 8 vR03_72

private theorem pR03_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 25 0 3 vR03_72 = vR03_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_64 : Nodes.pack (R.drop 64) 23500 25 0 3 0 = vR03_64 :=
  Nodes.suffix (start := 64) (count := 8) qR03_72 pR03_64

private noncomputable def vR03_56 : Nat :=
  fastBlock! R 23500 25 0 3 56 8 vR03_64

private theorem pR03_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 25 0 3 vR03_64 = vR03_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_56 : Nodes.pack (R.drop 56) 23500 25 0 3 0 = vR03_56 :=
  Nodes.suffix (start := 56) (count := 8) qR03_64 pR03_56

private noncomputable def vR03_48 : Nat :=
  fastBlock! R 23500 25 0 3 48 8 vR03_56

private theorem pR03_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 25 0 3 vR03_56 = vR03_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_48 : Nodes.pack (R.drop 48) 23500 25 0 3 0 = vR03_48 :=
  Nodes.suffix (start := 48) (count := 8) qR03_56 pR03_48

private noncomputable def vR03_40 : Nat :=
  fastBlock! R 23500 25 0 3 40 8 vR03_48

private theorem pR03_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 25 0 3 vR03_48 = vR03_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_40 : Nodes.pack (R.drop 40) 23500 25 0 3 0 = vR03_40 :=
  Nodes.suffix (start := 40) (count := 8) qR03_48 pR03_40

private noncomputable def vR03_32 : Nat :=
  fastBlock! R 23500 25 0 3 32 8 vR03_40

private theorem pR03_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 25 0 3 vR03_40 = vR03_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_32 : Nodes.pack (R.drop 32) 23500 25 0 3 0 = vR03_32 :=
  Nodes.suffix (start := 32) (count := 8) qR03_40 pR03_32

private noncomputable def vR03_24 : Nat :=
  fastBlock! R 23500 25 0 3 24 8 vR03_32

private theorem pR03_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 25 0 3 vR03_32 = vR03_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_24 : Nodes.pack (R.drop 24) 23500 25 0 3 0 = vR03_24 :=
  Nodes.suffix (start := 24) (count := 8) qR03_32 pR03_24

private noncomputable def vR03_16 : Nat :=
  fastBlock! R 23500 25 0 3 16 8 vR03_24

private theorem pR03_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 25 0 3 vR03_24 = vR03_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_16 : Nodes.pack (R.drop 16) 23500 25 0 3 0 = vR03_16 :=
  Nodes.suffix (start := 16) (count := 8) qR03_24 pR03_16

private noncomputable def vR03_8 : Nat :=
  fastBlock! R 23500 25 0 3 8 8 vR03_16

private theorem pR03_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 25 0 3 vR03_16 = vR03_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_8 : Nodes.pack (R.drop 8) 23500 25 0 3 0 = vR03_8 :=
  Nodes.suffix (start := 8) (count := 8) qR03_16 pR03_8

private noncomputable def vR03_0 : Nat :=
  fastBlock! R 23500 25 0 3 0 8 vR03_8

private theorem pR03_0 :
    Nodes.pack (R.take 8) 23500 25 0 3 vR03_8 = vR03_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_0 : Nodes.pack R 23500 25 0 3 0 = vR03_0 :=
  Nodes.first (count := 8) qR03_8 pR03_0

theorem verifyA03 : Nodes.widePack L 23500 25 0 3 0 = Nodes.widePack R 23500 25 0 3 0 := by
  exact (Nodes.widePack_eq L 23500 25 0 3 0).trans
    (qL03_0.trans ((show vL03_0 = vR03_0 from rfl).trans
      (qR03_0.symm.trans (Nodes.widePack_eq R 23500 25 0 3 0).symm)))

private noncomputable def vL04_228 : Nat :=
  fastBlock! L 23500 8 0 4 228 5 0

private theorem qL04_228 : Nodes.pack (L.drop 228) 23500 8 0 4 0 = vL04_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL04_216 : Nat :=
  fastBlock! L 23500 8 0 4 216 12 vL04_228

private theorem pL04_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 8 0 4 vL04_228 = vL04_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_216 : Nodes.pack (L.drop 216) 23500 8 0 4 0 = vL04_216 :=
  Nodes.suffix (start := 216) (count := 12) qL04_228 pL04_216

private noncomputable def vL04_204 : Nat :=
  fastBlock! L 23500 8 0 4 204 12 vL04_216

private theorem pL04_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 8 0 4 vL04_216 = vL04_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_204 : Nodes.pack (L.drop 204) 23500 8 0 4 0 = vL04_204 :=
  Nodes.suffix (start := 204) (count := 12) qL04_216 pL04_204

private noncomputable def vL04_192 : Nat :=
  fastBlock! L 23500 8 0 4 192 12 vL04_204

private theorem pL04_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 8 0 4 vL04_204 = vL04_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_192 : Nodes.pack (L.drop 192) 23500 8 0 4 0 = vL04_192 :=
  Nodes.suffix (start := 192) (count := 12) qL04_204 pL04_192

private noncomputable def vL04_180 : Nat :=
  fastBlock! L 23500 8 0 4 180 12 vL04_192

private theorem pL04_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 8 0 4 vL04_192 = vL04_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_180 : Nodes.pack (L.drop 180) 23500 8 0 4 0 = vL04_180 :=
  Nodes.suffix (start := 180) (count := 12) qL04_192 pL04_180

private noncomputable def vL04_168 : Nat :=
  fastBlock! L 23500 8 0 4 168 12 vL04_180

private theorem pL04_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 8 0 4 vL04_180 = vL04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_168 : Nodes.pack (L.drop 168) 23500 8 0 4 0 = vL04_168 :=
  Nodes.suffix (start := 168) (count := 12) qL04_180 pL04_168

private noncomputable def vL04_156 : Nat :=
  fastBlock! L 23500 8 0 4 156 12 vL04_168

private theorem pL04_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 8 0 4 vL04_168 = vL04_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_156 : Nodes.pack (L.drop 156) 23500 8 0 4 0 = vL04_156 :=
  Nodes.suffix (start := 156) (count := 12) qL04_168 pL04_156

private noncomputable def vL04_144 : Nat :=
  fastBlock! L 23500 8 0 4 144 12 vL04_156

private theorem pL04_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 8 0 4 vL04_156 = vL04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_144 : Nodes.pack (L.drop 144) 23500 8 0 4 0 = vL04_144 :=
  Nodes.suffix (start := 144) (count := 12) qL04_156 pL04_144

private noncomputable def vL04_132 : Nat :=
  fastBlock! L 23500 8 0 4 132 12 vL04_144

private theorem pL04_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 8 0 4 vL04_144 = vL04_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_132 : Nodes.pack (L.drop 132) 23500 8 0 4 0 = vL04_132 :=
  Nodes.suffix (start := 132) (count := 12) qL04_144 pL04_132

private noncomputable def vL04_120 : Nat :=
  fastBlock! L 23500 8 0 4 120 12 vL04_132

private theorem pL04_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 8 0 4 vL04_132 = vL04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_120 : Nodes.pack (L.drop 120) 23500 8 0 4 0 = vL04_120 :=
  Nodes.suffix (start := 120) (count := 12) qL04_132 pL04_120

private noncomputable def vL04_108 : Nat :=
  fastBlock! L 23500 8 0 4 108 12 vL04_120

private theorem pL04_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 8 0 4 vL04_120 = vL04_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_108 : Nodes.pack (L.drop 108) 23500 8 0 4 0 = vL04_108 :=
  Nodes.suffix (start := 108) (count := 12) qL04_120 pL04_108

private noncomputable def vL04_96 : Nat :=
  fastBlock! L 23500 8 0 4 96 12 vL04_108

private theorem pL04_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 8 0 4 vL04_108 = vL04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_96 : Nodes.pack (L.drop 96) 23500 8 0 4 0 = vL04_96 :=
  Nodes.suffix (start := 96) (count := 12) qL04_108 pL04_96

private noncomputable def vL04_84 : Nat :=
  fastBlock! L 23500 8 0 4 84 12 vL04_96

private theorem pL04_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 8 0 4 vL04_96 = vL04_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_84 : Nodes.pack (L.drop 84) 23500 8 0 4 0 = vL04_84 :=
  Nodes.suffix (start := 84) (count := 12) qL04_96 pL04_84

private noncomputable def vL04_72 : Nat :=
  fastBlock! L 23500 8 0 4 72 12 vL04_84

private theorem pL04_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 8 0 4 vL04_84 = vL04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_72 : Nodes.pack (L.drop 72) 23500 8 0 4 0 = vL04_72 :=
  Nodes.suffix (start := 72) (count := 12) qL04_84 pL04_72

private noncomputable def vL04_60 : Nat :=
  fastBlock! L 23500 8 0 4 60 12 vL04_72

private theorem pL04_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 8 0 4 vL04_72 = vL04_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_60 : Nodes.pack (L.drop 60) 23500 8 0 4 0 = vL04_60 :=
  Nodes.suffix (start := 60) (count := 12) qL04_72 pL04_60

private noncomputable def vL04_48 : Nat :=
  fastBlock! L 23500 8 0 4 48 12 vL04_60

private theorem pL04_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 8 0 4 vL04_60 = vL04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_48 : Nodes.pack (L.drop 48) 23500 8 0 4 0 = vL04_48 :=
  Nodes.suffix (start := 48) (count := 12) qL04_60 pL04_48

private noncomputable def vL04_36 : Nat :=
  fastBlock! L 23500 8 0 4 36 12 vL04_48

private theorem pL04_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 8 0 4 vL04_48 = vL04_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_36 : Nodes.pack (L.drop 36) 23500 8 0 4 0 = vL04_36 :=
  Nodes.suffix (start := 36) (count := 12) qL04_48 pL04_36

private noncomputable def vL04_24 : Nat :=
  fastBlock! L 23500 8 0 4 24 12 vL04_36

private theorem pL04_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 8 0 4 vL04_36 = vL04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_24 : Nodes.pack (L.drop 24) 23500 8 0 4 0 = vL04_24 :=
  Nodes.suffix (start := 24) (count := 12) qL04_36 pL04_24

private noncomputable def vL04_12 : Nat :=
  fastBlock! L 23500 8 0 4 12 12 vL04_24

private theorem pL04_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 8 0 4 vL04_24 = vL04_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_12 : Nodes.pack (L.drop 12) 23500 8 0 4 0 = vL04_12 :=
  Nodes.suffix (start := 12) (count := 12) qL04_24 pL04_12

private noncomputable def vL04_0 : Nat :=
  fastBlock! L 23500 8 0 4 0 12 vL04_12

private theorem pL04_0 :
    Nodes.pack (L.take 12) 23500 8 0 4 vL04_12 = vL04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL04_0 : Nodes.pack L 23500 8 0 4 0 = vL04_0 :=
  Nodes.first (count := 12) qL04_12 pL04_0

private noncomputable def vR04_228 : Nat :=
  fastBlock! R 23500 8 0 4 228 5 0

private theorem qR04_228 : Nodes.pack (R.drop 228) 23500 8 0 4 0 = vR04_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR04_216 : Nat :=
  fastBlock! R 23500 8 0 4 216 12 vR04_228

private theorem pR04_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 8 0 4 vR04_228 = vR04_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_216 : Nodes.pack (R.drop 216) 23500 8 0 4 0 = vR04_216 :=
  Nodes.suffix (start := 216) (count := 12) qR04_228 pR04_216

private noncomputable def vR04_204 : Nat :=
  fastBlock! R 23500 8 0 4 204 12 vR04_216

private theorem pR04_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 8 0 4 vR04_216 = vR04_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_204 : Nodes.pack (R.drop 204) 23500 8 0 4 0 = vR04_204 :=
  Nodes.suffix (start := 204) (count := 12) qR04_216 pR04_204

private noncomputable def vR04_192 : Nat :=
  fastBlock! R 23500 8 0 4 192 12 vR04_204

private theorem pR04_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 8 0 4 vR04_204 = vR04_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_192 : Nodes.pack (R.drop 192) 23500 8 0 4 0 = vR04_192 :=
  Nodes.suffix (start := 192) (count := 12) qR04_204 pR04_192

private noncomputable def vR04_180 : Nat :=
  fastBlock! R 23500 8 0 4 180 12 vR04_192

private theorem pR04_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 8 0 4 vR04_192 = vR04_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_180 : Nodes.pack (R.drop 180) 23500 8 0 4 0 = vR04_180 :=
  Nodes.suffix (start := 180) (count := 12) qR04_192 pR04_180

private noncomputable def vR04_168 : Nat :=
  fastBlock! R 23500 8 0 4 168 12 vR04_180

private theorem pR04_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 8 0 4 vR04_180 = vR04_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_168 : Nodes.pack (R.drop 168) 23500 8 0 4 0 = vR04_168 :=
  Nodes.suffix (start := 168) (count := 12) qR04_180 pR04_168

private noncomputable def vR04_156 : Nat :=
  fastBlock! R 23500 8 0 4 156 12 vR04_168

private theorem pR04_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 8 0 4 vR04_168 = vR04_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_156 : Nodes.pack (R.drop 156) 23500 8 0 4 0 = vR04_156 :=
  Nodes.suffix (start := 156) (count := 12) qR04_168 pR04_156

private noncomputable def vR04_144 : Nat :=
  fastBlock! R 23500 8 0 4 144 12 vR04_156

private theorem pR04_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 8 0 4 vR04_156 = vR04_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_144 : Nodes.pack (R.drop 144) 23500 8 0 4 0 = vR04_144 :=
  Nodes.suffix (start := 144) (count := 12) qR04_156 pR04_144

private noncomputable def vR04_132 : Nat :=
  fastBlock! R 23500 8 0 4 132 12 vR04_144

private theorem pR04_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 8 0 4 vR04_144 = vR04_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_132 : Nodes.pack (R.drop 132) 23500 8 0 4 0 = vR04_132 :=
  Nodes.suffix (start := 132) (count := 12) qR04_144 pR04_132

private noncomputable def vR04_120 : Nat :=
  fastBlock! R 23500 8 0 4 120 12 vR04_132

private theorem pR04_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 8 0 4 vR04_132 = vR04_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_120 : Nodes.pack (R.drop 120) 23500 8 0 4 0 = vR04_120 :=
  Nodes.suffix (start := 120) (count := 12) qR04_132 pR04_120

private noncomputable def vR04_108 : Nat :=
  fastBlock! R 23500 8 0 4 108 12 vR04_120

private theorem pR04_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 8 0 4 vR04_120 = vR04_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_108 : Nodes.pack (R.drop 108) 23500 8 0 4 0 = vR04_108 :=
  Nodes.suffix (start := 108) (count := 12) qR04_120 pR04_108

private noncomputable def vR04_96 : Nat :=
  fastBlock! R 23500 8 0 4 96 12 vR04_108

private theorem pR04_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 8 0 4 vR04_108 = vR04_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_96 : Nodes.pack (R.drop 96) 23500 8 0 4 0 = vR04_96 :=
  Nodes.suffix (start := 96) (count := 12) qR04_108 pR04_96

private noncomputable def vR04_84 : Nat :=
  fastBlock! R 23500 8 0 4 84 12 vR04_96

private theorem pR04_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 8 0 4 vR04_96 = vR04_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_84 : Nodes.pack (R.drop 84) 23500 8 0 4 0 = vR04_84 :=
  Nodes.suffix (start := 84) (count := 12) qR04_96 pR04_84

private noncomputable def vR04_72 : Nat :=
  fastBlock! R 23500 8 0 4 72 12 vR04_84

private theorem pR04_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 8 0 4 vR04_84 = vR04_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_72 : Nodes.pack (R.drop 72) 23500 8 0 4 0 = vR04_72 :=
  Nodes.suffix (start := 72) (count := 12) qR04_84 pR04_72

private noncomputable def vR04_60 : Nat :=
  fastBlock! R 23500 8 0 4 60 12 vR04_72

private theorem pR04_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 8 0 4 vR04_72 = vR04_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_60 : Nodes.pack (R.drop 60) 23500 8 0 4 0 = vR04_60 :=
  Nodes.suffix (start := 60) (count := 12) qR04_72 pR04_60

private noncomputable def vR04_48 : Nat :=
  fastBlock! R 23500 8 0 4 48 12 vR04_60

private theorem pR04_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 8 0 4 vR04_60 = vR04_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_48 : Nodes.pack (R.drop 48) 23500 8 0 4 0 = vR04_48 :=
  Nodes.suffix (start := 48) (count := 12) qR04_60 pR04_48

private noncomputable def vR04_36 : Nat :=
  fastBlock! R 23500 8 0 4 36 12 vR04_48

private theorem pR04_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 8 0 4 vR04_48 = vR04_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_36 : Nodes.pack (R.drop 36) 23500 8 0 4 0 = vR04_36 :=
  Nodes.suffix (start := 36) (count := 12) qR04_48 pR04_36

private noncomputable def vR04_24 : Nat :=
  fastBlock! R 23500 8 0 4 24 12 vR04_36

private theorem pR04_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 8 0 4 vR04_36 = vR04_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_24 : Nodes.pack (R.drop 24) 23500 8 0 4 0 = vR04_24 :=
  Nodes.suffix (start := 24) (count := 12) qR04_36 pR04_24

private noncomputable def vR04_12 : Nat :=
  fastBlock! R 23500 8 0 4 12 12 vR04_24

private theorem pR04_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 8 0 4 vR04_24 = vR04_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_12 : Nodes.pack (R.drop 12) 23500 8 0 4 0 = vR04_12 :=
  Nodes.suffix (start := 12) (count := 12) qR04_24 pR04_12

private noncomputable def vR04_0 : Nat :=
  fastBlock! R 23500 8 0 4 0 12 vR04_12

private theorem pR04_0 :
    Nodes.pack (R.take 12) 23500 8 0 4 vR04_12 = vR04_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR04_0 : Nodes.pack R 23500 8 0 4 0 = vR04_0 :=
  Nodes.first (count := 12) qR04_12 pR04_0

theorem verifyA04 : Nodes.widePack L 23500 8 0 4 0 = Nodes.widePack R 23500 8 0 4 0 := by
  exact (Nodes.widePack_eq L 23500 8 0 4 0).trans
    (qL04_0.trans ((show vL04_0 = vR04_0 from rfl).trans
      (qR04_0.symm.trans (Nodes.widePack_eq R 23500 8 0 4 0).symm)))

private noncomputable def vL05_232 : Nat :=
  fastBlock! L 23500 24 0 5 232 1 0

private theorem qL05_232 : Nodes.pack (L.drop 232) 23500 24 0 5 0 = vL05_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL05_224 : Nat :=
  fastBlock! L 23500 24 0 5 224 8 vL05_232

private theorem pL05_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 24 0 5 vL05_232 = vL05_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_224 : Nodes.pack (L.drop 224) 23500 24 0 5 0 = vL05_224 :=
  Nodes.suffix (start := 224) (count := 8) qL05_232 pL05_224

private noncomputable def vL05_216 : Nat :=
  fastBlock! L 23500 24 0 5 216 8 vL05_224

private theorem pL05_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 24 0 5 vL05_224 = vL05_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_216 : Nodes.pack (L.drop 216) 23500 24 0 5 0 = vL05_216 :=
  Nodes.suffix (start := 216) (count := 8) qL05_224 pL05_216

private noncomputable def vL05_208 : Nat :=
  fastBlock! L 23500 24 0 5 208 8 vL05_216

private theorem pL05_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 24 0 5 vL05_216 = vL05_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_208 : Nodes.pack (L.drop 208) 23500 24 0 5 0 = vL05_208 :=
  Nodes.suffix (start := 208) (count := 8) qL05_216 pL05_208

private noncomputable def vL05_200 : Nat :=
  fastBlock! L 23500 24 0 5 200 8 vL05_208

private theorem pL05_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 24 0 5 vL05_208 = vL05_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_200 : Nodes.pack (L.drop 200) 23500 24 0 5 0 = vL05_200 :=
  Nodes.suffix (start := 200) (count := 8) qL05_208 pL05_200

private noncomputable def vL05_192 : Nat :=
  fastBlock! L 23500 24 0 5 192 8 vL05_200

private theorem pL05_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 24 0 5 vL05_200 = vL05_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_192 : Nodes.pack (L.drop 192) 23500 24 0 5 0 = vL05_192 :=
  Nodes.suffix (start := 192) (count := 8) qL05_200 pL05_192

private noncomputable def vL05_184 : Nat :=
  fastBlock! L 23500 24 0 5 184 8 vL05_192

private theorem pL05_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 24 0 5 vL05_192 = vL05_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_184 : Nodes.pack (L.drop 184) 23500 24 0 5 0 = vL05_184 :=
  Nodes.suffix (start := 184) (count := 8) qL05_192 pL05_184

private noncomputable def vL05_176 : Nat :=
  fastBlock! L 23500 24 0 5 176 8 vL05_184

private theorem pL05_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 24 0 5 vL05_184 = vL05_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_176 : Nodes.pack (L.drop 176) 23500 24 0 5 0 = vL05_176 :=
  Nodes.suffix (start := 176) (count := 8) qL05_184 pL05_176

private noncomputable def vL05_168 : Nat :=
  fastBlock! L 23500 24 0 5 168 8 vL05_176

private theorem pL05_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 24 0 5 vL05_176 = vL05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_168 : Nodes.pack (L.drop 168) 23500 24 0 5 0 = vL05_168 :=
  Nodes.suffix (start := 168) (count := 8) qL05_176 pL05_168

private noncomputable def vL05_160 : Nat :=
  fastBlock! L 23500 24 0 5 160 8 vL05_168

private theorem pL05_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 24 0 5 vL05_168 = vL05_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_160 : Nodes.pack (L.drop 160) 23500 24 0 5 0 = vL05_160 :=
  Nodes.suffix (start := 160) (count := 8) qL05_168 pL05_160

private noncomputable def vL05_152 : Nat :=
  fastBlock! L 23500 24 0 5 152 8 vL05_160

private theorem pL05_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 24 0 5 vL05_160 = vL05_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_152 : Nodes.pack (L.drop 152) 23500 24 0 5 0 = vL05_152 :=
  Nodes.suffix (start := 152) (count := 8) qL05_160 pL05_152

private noncomputable def vL05_144 : Nat :=
  fastBlock! L 23500 24 0 5 144 8 vL05_152

private theorem pL05_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 24 0 5 vL05_152 = vL05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_144 : Nodes.pack (L.drop 144) 23500 24 0 5 0 = vL05_144 :=
  Nodes.suffix (start := 144) (count := 8) qL05_152 pL05_144

private noncomputable def vL05_136 : Nat :=
  fastBlock! L 23500 24 0 5 136 8 vL05_144

private theorem pL05_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 24 0 5 vL05_144 = vL05_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_136 : Nodes.pack (L.drop 136) 23500 24 0 5 0 = vL05_136 :=
  Nodes.suffix (start := 136) (count := 8) qL05_144 pL05_136

private noncomputable def vL05_128 : Nat :=
  fastBlock! L 23500 24 0 5 128 8 vL05_136

private theorem pL05_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 24 0 5 vL05_136 = vL05_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_128 : Nodes.pack (L.drop 128) 23500 24 0 5 0 = vL05_128 :=
  Nodes.suffix (start := 128) (count := 8) qL05_136 pL05_128

private noncomputable def vL05_120 : Nat :=
  fastBlock! L 23500 24 0 5 120 8 vL05_128

private theorem pL05_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 24 0 5 vL05_128 = vL05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_120 : Nodes.pack (L.drop 120) 23500 24 0 5 0 = vL05_120 :=
  Nodes.suffix (start := 120) (count := 8) qL05_128 pL05_120

private noncomputable def vL05_112 : Nat :=
  fastBlock! L 23500 24 0 5 112 8 vL05_120

private theorem pL05_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 24 0 5 vL05_120 = vL05_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_112 : Nodes.pack (L.drop 112) 23500 24 0 5 0 = vL05_112 :=
  Nodes.suffix (start := 112) (count := 8) qL05_120 pL05_112

private noncomputable def vL05_104 : Nat :=
  fastBlock! L 23500 24 0 5 104 8 vL05_112

private theorem pL05_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 24 0 5 vL05_112 = vL05_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_104 : Nodes.pack (L.drop 104) 23500 24 0 5 0 = vL05_104 :=
  Nodes.suffix (start := 104) (count := 8) qL05_112 pL05_104

private noncomputable def vL05_96 : Nat :=
  fastBlock! L 23500 24 0 5 96 8 vL05_104

private theorem pL05_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 24 0 5 vL05_104 = vL05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_96 : Nodes.pack (L.drop 96) 23500 24 0 5 0 = vL05_96 :=
  Nodes.suffix (start := 96) (count := 8) qL05_104 pL05_96

private noncomputable def vL05_88 : Nat :=
  fastBlock! L 23500 24 0 5 88 8 vL05_96

private theorem pL05_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 24 0 5 vL05_96 = vL05_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_88 : Nodes.pack (L.drop 88) 23500 24 0 5 0 = vL05_88 :=
  Nodes.suffix (start := 88) (count := 8) qL05_96 pL05_88

private noncomputable def vL05_80 : Nat :=
  fastBlock! L 23500 24 0 5 80 8 vL05_88

private theorem pL05_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 24 0 5 vL05_88 = vL05_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_80 : Nodes.pack (L.drop 80) 23500 24 0 5 0 = vL05_80 :=
  Nodes.suffix (start := 80) (count := 8) qL05_88 pL05_80

private noncomputable def vL05_72 : Nat :=
  fastBlock! L 23500 24 0 5 72 8 vL05_80

private theorem pL05_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 24 0 5 vL05_80 = vL05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_72 : Nodes.pack (L.drop 72) 23500 24 0 5 0 = vL05_72 :=
  Nodes.suffix (start := 72) (count := 8) qL05_80 pL05_72

private noncomputable def vL05_64 : Nat :=
  fastBlock! L 23500 24 0 5 64 8 vL05_72

private theorem pL05_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 24 0 5 vL05_72 = vL05_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_64 : Nodes.pack (L.drop 64) 23500 24 0 5 0 = vL05_64 :=
  Nodes.suffix (start := 64) (count := 8) qL05_72 pL05_64

private noncomputable def vL05_56 : Nat :=
  fastBlock! L 23500 24 0 5 56 8 vL05_64

private theorem pL05_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 24 0 5 vL05_64 = vL05_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_56 : Nodes.pack (L.drop 56) 23500 24 0 5 0 = vL05_56 :=
  Nodes.suffix (start := 56) (count := 8) qL05_64 pL05_56

private noncomputable def vL05_48 : Nat :=
  fastBlock! L 23500 24 0 5 48 8 vL05_56

private theorem pL05_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 24 0 5 vL05_56 = vL05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_48 : Nodes.pack (L.drop 48) 23500 24 0 5 0 = vL05_48 :=
  Nodes.suffix (start := 48) (count := 8) qL05_56 pL05_48

private noncomputable def vL05_40 : Nat :=
  fastBlock! L 23500 24 0 5 40 8 vL05_48

private theorem pL05_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 24 0 5 vL05_48 = vL05_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_40 : Nodes.pack (L.drop 40) 23500 24 0 5 0 = vL05_40 :=
  Nodes.suffix (start := 40) (count := 8) qL05_48 pL05_40

private noncomputable def vL05_32 : Nat :=
  fastBlock! L 23500 24 0 5 32 8 vL05_40

private theorem pL05_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 24 0 5 vL05_40 = vL05_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_32 : Nodes.pack (L.drop 32) 23500 24 0 5 0 = vL05_32 :=
  Nodes.suffix (start := 32) (count := 8) qL05_40 pL05_32

private noncomputable def vL05_24 : Nat :=
  fastBlock! L 23500 24 0 5 24 8 vL05_32

private theorem pL05_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 24 0 5 vL05_32 = vL05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_24 : Nodes.pack (L.drop 24) 23500 24 0 5 0 = vL05_24 :=
  Nodes.suffix (start := 24) (count := 8) qL05_32 pL05_24

private noncomputable def vL05_16 : Nat :=
  fastBlock! L 23500 24 0 5 16 8 vL05_24

private theorem pL05_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 24 0 5 vL05_24 = vL05_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_16 : Nodes.pack (L.drop 16) 23500 24 0 5 0 = vL05_16 :=
  Nodes.suffix (start := 16) (count := 8) qL05_24 pL05_16

private noncomputable def vL05_8 : Nat :=
  fastBlock! L 23500 24 0 5 8 8 vL05_16

private theorem pL05_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 24 0 5 vL05_16 = vL05_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_8 : Nodes.pack (L.drop 8) 23500 24 0 5 0 = vL05_8 :=
  Nodes.suffix (start := 8) (count := 8) qL05_16 pL05_8

private noncomputable def vL05_0 : Nat :=
  fastBlock! L 23500 24 0 5 0 8 vL05_8

private theorem pL05_0 :
    Nodes.pack (L.take 8) 23500 24 0 5 vL05_8 = vL05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL05_0 : Nodes.pack L 23500 24 0 5 0 = vL05_0 :=
  Nodes.first (count := 8) qL05_8 pL05_0

private noncomputable def vR05_232 : Nat :=
  fastBlock! R 23500 24 0 5 232 1 0

private theorem qR05_232 : Nodes.pack (R.drop 232) 23500 24 0 5 0 = vR05_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR05_224 : Nat :=
  fastBlock! R 23500 24 0 5 224 8 vR05_232

private theorem pR05_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 24 0 5 vR05_232 = vR05_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_224 : Nodes.pack (R.drop 224) 23500 24 0 5 0 = vR05_224 :=
  Nodes.suffix (start := 224) (count := 8) qR05_232 pR05_224

private noncomputable def vR05_216 : Nat :=
  fastBlock! R 23500 24 0 5 216 8 vR05_224

private theorem pR05_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 24 0 5 vR05_224 = vR05_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_216 : Nodes.pack (R.drop 216) 23500 24 0 5 0 = vR05_216 :=
  Nodes.suffix (start := 216) (count := 8) qR05_224 pR05_216

private noncomputable def vR05_208 : Nat :=
  fastBlock! R 23500 24 0 5 208 8 vR05_216

private theorem pR05_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 24 0 5 vR05_216 = vR05_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_208 : Nodes.pack (R.drop 208) 23500 24 0 5 0 = vR05_208 :=
  Nodes.suffix (start := 208) (count := 8) qR05_216 pR05_208

private noncomputable def vR05_200 : Nat :=
  fastBlock! R 23500 24 0 5 200 8 vR05_208

private theorem pR05_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 24 0 5 vR05_208 = vR05_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_200 : Nodes.pack (R.drop 200) 23500 24 0 5 0 = vR05_200 :=
  Nodes.suffix (start := 200) (count := 8) qR05_208 pR05_200

private noncomputable def vR05_192 : Nat :=
  fastBlock! R 23500 24 0 5 192 8 vR05_200

private theorem pR05_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 24 0 5 vR05_200 = vR05_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_192 : Nodes.pack (R.drop 192) 23500 24 0 5 0 = vR05_192 :=
  Nodes.suffix (start := 192) (count := 8) qR05_200 pR05_192

private noncomputable def vR05_184 : Nat :=
  fastBlock! R 23500 24 0 5 184 8 vR05_192

private theorem pR05_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 24 0 5 vR05_192 = vR05_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_184 : Nodes.pack (R.drop 184) 23500 24 0 5 0 = vR05_184 :=
  Nodes.suffix (start := 184) (count := 8) qR05_192 pR05_184

private noncomputable def vR05_176 : Nat :=
  fastBlock! R 23500 24 0 5 176 8 vR05_184

private theorem pR05_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 24 0 5 vR05_184 = vR05_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_176 : Nodes.pack (R.drop 176) 23500 24 0 5 0 = vR05_176 :=
  Nodes.suffix (start := 176) (count := 8) qR05_184 pR05_176

private noncomputable def vR05_168 : Nat :=
  fastBlock! R 23500 24 0 5 168 8 vR05_176

private theorem pR05_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 24 0 5 vR05_176 = vR05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_168 : Nodes.pack (R.drop 168) 23500 24 0 5 0 = vR05_168 :=
  Nodes.suffix (start := 168) (count := 8) qR05_176 pR05_168

private noncomputable def vR05_160 : Nat :=
  fastBlock! R 23500 24 0 5 160 8 vR05_168

private theorem pR05_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 24 0 5 vR05_168 = vR05_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_160 : Nodes.pack (R.drop 160) 23500 24 0 5 0 = vR05_160 :=
  Nodes.suffix (start := 160) (count := 8) qR05_168 pR05_160

private noncomputable def vR05_152 : Nat :=
  fastBlock! R 23500 24 0 5 152 8 vR05_160

private theorem pR05_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 24 0 5 vR05_160 = vR05_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_152 : Nodes.pack (R.drop 152) 23500 24 0 5 0 = vR05_152 :=
  Nodes.suffix (start := 152) (count := 8) qR05_160 pR05_152

private noncomputable def vR05_144 : Nat :=
  fastBlock! R 23500 24 0 5 144 8 vR05_152

private theorem pR05_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 24 0 5 vR05_152 = vR05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_144 : Nodes.pack (R.drop 144) 23500 24 0 5 0 = vR05_144 :=
  Nodes.suffix (start := 144) (count := 8) qR05_152 pR05_144

private noncomputable def vR05_136 : Nat :=
  fastBlock! R 23500 24 0 5 136 8 vR05_144

private theorem pR05_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 24 0 5 vR05_144 = vR05_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_136 : Nodes.pack (R.drop 136) 23500 24 0 5 0 = vR05_136 :=
  Nodes.suffix (start := 136) (count := 8) qR05_144 pR05_136

private noncomputable def vR05_128 : Nat :=
  fastBlock! R 23500 24 0 5 128 8 vR05_136

private theorem pR05_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 24 0 5 vR05_136 = vR05_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_128 : Nodes.pack (R.drop 128) 23500 24 0 5 0 = vR05_128 :=
  Nodes.suffix (start := 128) (count := 8) qR05_136 pR05_128

private noncomputable def vR05_120 : Nat :=
  fastBlock! R 23500 24 0 5 120 8 vR05_128

private theorem pR05_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 24 0 5 vR05_128 = vR05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_120 : Nodes.pack (R.drop 120) 23500 24 0 5 0 = vR05_120 :=
  Nodes.suffix (start := 120) (count := 8) qR05_128 pR05_120

private noncomputable def vR05_112 : Nat :=
  fastBlock! R 23500 24 0 5 112 8 vR05_120

private theorem pR05_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 24 0 5 vR05_120 = vR05_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_112 : Nodes.pack (R.drop 112) 23500 24 0 5 0 = vR05_112 :=
  Nodes.suffix (start := 112) (count := 8) qR05_120 pR05_112

private noncomputable def vR05_104 : Nat :=
  fastBlock! R 23500 24 0 5 104 8 vR05_112

private theorem pR05_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 24 0 5 vR05_112 = vR05_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_104 : Nodes.pack (R.drop 104) 23500 24 0 5 0 = vR05_104 :=
  Nodes.suffix (start := 104) (count := 8) qR05_112 pR05_104

private noncomputable def vR05_96 : Nat :=
  fastBlock! R 23500 24 0 5 96 8 vR05_104

private theorem pR05_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 24 0 5 vR05_104 = vR05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_96 : Nodes.pack (R.drop 96) 23500 24 0 5 0 = vR05_96 :=
  Nodes.suffix (start := 96) (count := 8) qR05_104 pR05_96

private noncomputable def vR05_88 : Nat :=
  fastBlock! R 23500 24 0 5 88 8 vR05_96

private theorem pR05_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 24 0 5 vR05_96 = vR05_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_88 : Nodes.pack (R.drop 88) 23500 24 0 5 0 = vR05_88 :=
  Nodes.suffix (start := 88) (count := 8) qR05_96 pR05_88

private noncomputable def vR05_80 : Nat :=
  fastBlock! R 23500 24 0 5 80 8 vR05_88

private theorem pR05_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 24 0 5 vR05_88 = vR05_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_80 : Nodes.pack (R.drop 80) 23500 24 0 5 0 = vR05_80 :=
  Nodes.suffix (start := 80) (count := 8) qR05_88 pR05_80

private noncomputable def vR05_72 : Nat :=
  fastBlock! R 23500 24 0 5 72 8 vR05_80

private theorem pR05_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 24 0 5 vR05_80 = vR05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_72 : Nodes.pack (R.drop 72) 23500 24 0 5 0 = vR05_72 :=
  Nodes.suffix (start := 72) (count := 8) qR05_80 pR05_72

private noncomputable def vR05_64 : Nat :=
  fastBlock! R 23500 24 0 5 64 8 vR05_72

private theorem pR05_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 24 0 5 vR05_72 = vR05_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_64 : Nodes.pack (R.drop 64) 23500 24 0 5 0 = vR05_64 :=
  Nodes.suffix (start := 64) (count := 8) qR05_72 pR05_64

private noncomputable def vR05_56 : Nat :=
  fastBlock! R 23500 24 0 5 56 8 vR05_64

private theorem pR05_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 24 0 5 vR05_64 = vR05_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_56 : Nodes.pack (R.drop 56) 23500 24 0 5 0 = vR05_56 :=
  Nodes.suffix (start := 56) (count := 8) qR05_64 pR05_56

private noncomputable def vR05_48 : Nat :=
  fastBlock! R 23500 24 0 5 48 8 vR05_56

private theorem pR05_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 24 0 5 vR05_56 = vR05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_48 : Nodes.pack (R.drop 48) 23500 24 0 5 0 = vR05_48 :=
  Nodes.suffix (start := 48) (count := 8) qR05_56 pR05_48

private noncomputable def vR05_40 : Nat :=
  fastBlock! R 23500 24 0 5 40 8 vR05_48

private theorem pR05_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 24 0 5 vR05_48 = vR05_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_40 : Nodes.pack (R.drop 40) 23500 24 0 5 0 = vR05_40 :=
  Nodes.suffix (start := 40) (count := 8) qR05_48 pR05_40

private noncomputable def vR05_32 : Nat :=
  fastBlock! R 23500 24 0 5 32 8 vR05_40

private theorem pR05_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 24 0 5 vR05_40 = vR05_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_32 : Nodes.pack (R.drop 32) 23500 24 0 5 0 = vR05_32 :=
  Nodes.suffix (start := 32) (count := 8) qR05_40 pR05_32

private noncomputable def vR05_24 : Nat :=
  fastBlock! R 23500 24 0 5 24 8 vR05_32

private theorem pR05_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 24 0 5 vR05_32 = vR05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_24 : Nodes.pack (R.drop 24) 23500 24 0 5 0 = vR05_24 :=
  Nodes.suffix (start := 24) (count := 8) qR05_32 pR05_24

private noncomputable def vR05_16 : Nat :=
  fastBlock! R 23500 24 0 5 16 8 vR05_24

private theorem pR05_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 24 0 5 vR05_24 = vR05_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_16 : Nodes.pack (R.drop 16) 23500 24 0 5 0 = vR05_16 :=
  Nodes.suffix (start := 16) (count := 8) qR05_24 pR05_16

private noncomputable def vR05_8 : Nat :=
  fastBlock! R 23500 24 0 5 8 8 vR05_16

private theorem pR05_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 24 0 5 vR05_16 = vR05_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_8 : Nodes.pack (R.drop 8) 23500 24 0 5 0 = vR05_8 :=
  Nodes.suffix (start := 8) (count := 8) qR05_16 pR05_8

private noncomputable def vR05_0 : Nat :=
  fastBlock! R 23500 24 0 5 0 8 vR05_8

private theorem pR05_0 :
    Nodes.pack (R.take 8) 23500 24 0 5 vR05_8 = vR05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR05_0 : Nodes.pack R 23500 24 0 5 0 = vR05_0 :=
  Nodes.first (count := 8) qR05_8 pR05_0

theorem verifyA05 : Nodes.widePack L 23500 24 0 5 0 = Nodes.widePack R 23500 24 0 5 0 := by
  exact (Nodes.widePack_eq L 23500 24 0 5 0).trans
    (qL05_0.trans ((show vL05_0 = vR05_0 from rfl).trans
      (qR05_0.symm.trans (Nodes.widePack_eq R 23500 24 0 5 0).symm)))

private noncomputable def vL06_228 : Nat :=
  fastBlock! L 23500 13 0 6 228 5 0

private theorem qL06_228 : Nodes.pack (L.drop 228) 23500 13 0 6 0 = vL06_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL06_216 : Nat :=
  fastBlock! L 23500 13 0 6 216 12 vL06_228

private theorem pL06_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 13 0 6 vL06_228 = vL06_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_216 : Nodes.pack (L.drop 216) 23500 13 0 6 0 = vL06_216 :=
  Nodes.suffix (start := 216) (count := 12) qL06_228 pL06_216

private noncomputable def vL06_204 : Nat :=
  fastBlock! L 23500 13 0 6 204 12 vL06_216

private theorem pL06_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 13 0 6 vL06_216 = vL06_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_204 : Nodes.pack (L.drop 204) 23500 13 0 6 0 = vL06_204 :=
  Nodes.suffix (start := 204) (count := 12) qL06_216 pL06_204

private noncomputable def vL06_192 : Nat :=
  fastBlock! L 23500 13 0 6 192 12 vL06_204

private theorem pL06_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 13 0 6 vL06_204 = vL06_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_192 : Nodes.pack (L.drop 192) 23500 13 0 6 0 = vL06_192 :=
  Nodes.suffix (start := 192) (count := 12) qL06_204 pL06_192

private noncomputable def vL06_180 : Nat :=
  fastBlock! L 23500 13 0 6 180 12 vL06_192

private theorem pL06_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 13 0 6 vL06_192 = vL06_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_180 : Nodes.pack (L.drop 180) 23500 13 0 6 0 = vL06_180 :=
  Nodes.suffix (start := 180) (count := 12) qL06_192 pL06_180

private noncomputable def vL06_168 : Nat :=
  fastBlock! L 23500 13 0 6 168 12 vL06_180

private theorem pL06_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 13 0 6 vL06_180 = vL06_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_168 : Nodes.pack (L.drop 168) 23500 13 0 6 0 = vL06_168 :=
  Nodes.suffix (start := 168) (count := 12) qL06_180 pL06_168

private noncomputable def vL06_156 : Nat :=
  fastBlock! L 23500 13 0 6 156 12 vL06_168

private theorem pL06_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 13 0 6 vL06_168 = vL06_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_156 : Nodes.pack (L.drop 156) 23500 13 0 6 0 = vL06_156 :=
  Nodes.suffix (start := 156) (count := 12) qL06_168 pL06_156

private noncomputable def vL06_144 : Nat :=
  fastBlock! L 23500 13 0 6 144 12 vL06_156

private theorem pL06_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 13 0 6 vL06_156 = vL06_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_144 : Nodes.pack (L.drop 144) 23500 13 0 6 0 = vL06_144 :=
  Nodes.suffix (start := 144) (count := 12) qL06_156 pL06_144

private noncomputable def vL06_132 : Nat :=
  fastBlock! L 23500 13 0 6 132 12 vL06_144

private theorem pL06_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 13 0 6 vL06_144 = vL06_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_132 : Nodes.pack (L.drop 132) 23500 13 0 6 0 = vL06_132 :=
  Nodes.suffix (start := 132) (count := 12) qL06_144 pL06_132

private noncomputable def vL06_120 : Nat :=
  fastBlock! L 23500 13 0 6 120 12 vL06_132

private theorem pL06_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 13 0 6 vL06_132 = vL06_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_120 : Nodes.pack (L.drop 120) 23500 13 0 6 0 = vL06_120 :=
  Nodes.suffix (start := 120) (count := 12) qL06_132 pL06_120

private noncomputable def vL06_108 : Nat :=
  fastBlock! L 23500 13 0 6 108 12 vL06_120

private theorem pL06_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 13 0 6 vL06_120 = vL06_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_108 : Nodes.pack (L.drop 108) 23500 13 0 6 0 = vL06_108 :=
  Nodes.suffix (start := 108) (count := 12) qL06_120 pL06_108

private noncomputable def vL06_96 : Nat :=
  fastBlock! L 23500 13 0 6 96 12 vL06_108

private theorem pL06_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 13 0 6 vL06_108 = vL06_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_96 : Nodes.pack (L.drop 96) 23500 13 0 6 0 = vL06_96 :=
  Nodes.suffix (start := 96) (count := 12) qL06_108 pL06_96

private noncomputable def vL06_84 : Nat :=
  fastBlock! L 23500 13 0 6 84 12 vL06_96

private theorem pL06_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 13 0 6 vL06_96 = vL06_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_84 : Nodes.pack (L.drop 84) 23500 13 0 6 0 = vL06_84 :=
  Nodes.suffix (start := 84) (count := 12) qL06_96 pL06_84

private noncomputable def vL06_72 : Nat :=
  fastBlock! L 23500 13 0 6 72 12 vL06_84

private theorem pL06_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 13 0 6 vL06_84 = vL06_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_72 : Nodes.pack (L.drop 72) 23500 13 0 6 0 = vL06_72 :=
  Nodes.suffix (start := 72) (count := 12) qL06_84 pL06_72

private noncomputable def vL06_60 : Nat :=
  fastBlock! L 23500 13 0 6 60 12 vL06_72

private theorem pL06_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 13 0 6 vL06_72 = vL06_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_60 : Nodes.pack (L.drop 60) 23500 13 0 6 0 = vL06_60 :=
  Nodes.suffix (start := 60) (count := 12) qL06_72 pL06_60

private noncomputable def vL06_48 : Nat :=
  fastBlock! L 23500 13 0 6 48 12 vL06_60

private theorem pL06_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 13 0 6 vL06_60 = vL06_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_48 : Nodes.pack (L.drop 48) 23500 13 0 6 0 = vL06_48 :=
  Nodes.suffix (start := 48) (count := 12) qL06_60 pL06_48

private noncomputable def vL06_36 : Nat :=
  fastBlock! L 23500 13 0 6 36 12 vL06_48

private theorem pL06_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 13 0 6 vL06_48 = vL06_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_36 : Nodes.pack (L.drop 36) 23500 13 0 6 0 = vL06_36 :=
  Nodes.suffix (start := 36) (count := 12) qL06_48 pL06_36

private noncomputable def vL06_24 : Nat :=
  fastBlock! L 23500 13 0 6 24 12 vL06_36

private theorem pL06_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 13 0 6 vL06_36 = vL06_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_24 : Nodes.pack (L.drop 24) 23500 13 0 6 0 = vL06_24 :=
  Nodes.suffix (start := 24) (count := 12) qL06_36 pL06_24

private noncomputable def vL06_12 : Nat :=
  fastBlock! L 23500 13 0 6 12 12 vL06_24

private theorem pL06_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 13 0 6 vL06_24 = vL06_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_12 : Nodes.pack (L.drop 12) 23500 13 0 6 0 = vL06_12 :=
  Nodes.suffix (start := 12) (count := 12) qL06_24 pL06_12

private noncomputable def vL06_0 : Nat :=
  fastBlock! L 23500 13 0 6 0 12 vL06_12

private theorem pL06_0 :
    Nodes.pack (L.take 12) 23500 13 0 6 vL06_12 = vL06_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL06_0 : Nodes.pack L 23500 13 0 6 0 = vL06_0 :=
  Nodes.first (count := 12) qL06_12 pL06_0

private noncomputable def vR06_228 : Nat :=
  fastBlock! R 23500 13 0 6 228 5 0

private theorem qR06_228 : Nodes.pack (R.drop 228) 23500 13 0 6 0 = vR06_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR06_216 : Nat :=
  fastBlock! R 23500 13 0 6 216 12 vR06_228

private theorem pR06_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 13 0 6 vR06_228 = vR06_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_216 : Nodes.pack (R.drop 216) 23500 13 0 6 0 = vR06_216 :=
  Nodes.suffix (start := 216) (count := 12) qR06_228 pR06_216

private noncomputable def vR06_204 : Nat :=
  fastBlock! R 23500 13 0 6 204 12 vR06_216

private theorem pR06_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 13 0 6 vR06_216 = vR06_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_204 : Nodes.pack (R.drop 204) 23500 13 0 6 0 = vR06_204 :=
  Nodes.suffix (start := 204) (count := 12) qR06_216 pR06_204

private noncomputable def vR06_192 : Nat :=
  fastBlock! R 23500 13 0 6 192 12 vR06_204

private theorem pR06_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 13 0 6 vR06_204 = vR06_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_192 : Nodes.pack (R.drop 192) 23500 13 0 6 0 = vR06_192 :=
  Nodes.suffix (start := 192) (count := 12) qR06_204 pR06_192

private noncomputable def vR06_180 : Nat :=
  fastBlock! R 23500 13 0 6 180 12 vR06_192

private theorem pR06_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 13 0 6 vR06_192 = vR06_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_180 : Nodes.pack (R.drop 180) 23500 13 0 6 0 = vR06_180 :=
  Nodes.suffix (start := 180) (count := 12) qR06_192 pR06_180

private noncomputable def vR06_168 : Nat :=
  fastBlock! R 23500 13 0 6 168 12 vR06_180

private theorem pR06_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 13 0 6 vR06_180 = vR06_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_168 : Nodes.pack (R.drop 168) 23500 13 0 6 0 = vR06_168 :=
  Nodes.suffix (start := 168) (count := 12) qR06_180 pR06_168

private noncomputable def vR06_156 : Nat :=
  fastBlock! R 23500 13 0 6 156 12 vR06_168

private theorem pR06_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 13 0 6 vR06_168 = vR06_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_156 : Nodes.pack (R.drop 156) 23500 13 0 6 0 = vR06_156 :=
  Nodes.suffix (start := 156) (count := 12) qR06_168 pR06_156

private noncomputable def vR06_144 : Nat :=
  fastBlock! R 23500 13 0 6 144 12 vR06_156

private theorem pR06_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 13 0 6 vR06_156 = vR06_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_144 : Nodes.pack (R.drop 144) 23500 13 0 6 0 = vR06_144 :=
  Nodes.suffix (start := 144) (count := 12) qR06_156 pR06_144

private noncomputable def vR06_132 : Nat :=
  fastBlock! R 23500 13 0 6 132 12 vR06_144

private theorem pR06_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 13 0 6 vR06_144 = vR06_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_132 : Nodes.pack (R.drop 132) 23500 13 0 6 0 = vR06_132 :=
  Nodes.suffix (start := 132) (count := 12) qR06_144 pR06_132

private noncomputable def vR06_120 : Nat :=
  fastBlock! R 23500 13 0 6 120 12 vR06_132

private theorem pR06_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 13 0 6 vR06_132 = vR06_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_120 : Nodes.pack (R.drop 120) 23500 13 0 6 0 = vR06_120 :=
  Nodes.suffix (start := 120) (count := 12) qR06_132 pR06_120

private noncomputable def vR06_108 : Nat :=
  fastBlock! R 23500 13 0 6 108 12 vR06_120

private theorem pR06_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 13 0 6 vR06_120 = vR06_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_108 : Nodes.pack (R.drop 108) 23500 13 0 6 0 = vR06_108 :=
  Nodes.suffix (start := 108) (count := 12) qR06_120 pR06_108

private noncomputable def vR06_96 : Nat :=
  fastBlock! R 23500 13 0 6 96 12 vR06_108

private theorem pR06_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 13 0 6 vR06_108 = vR06_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_96 : Nodes.pack (R.drop 96) 23500 13 0 6 0 = vR06_96 :=
  Nodes.suffix (start := 96) (count := 12) qR06_108 pR06_96

private noncomputable def vR06_84 : Nat :=
  fastBlock! R 23500 13 0 6 84 12 vR06_96

private theorem pR06_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 13 0 6 vR06_96 = vR06_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_84 : Nodes.pack (R.drop 84) 23500 13 0 6 0 = vR06_84 :=
  Nodes.suffix (start := 84) (count := 12) qR06_96 pR06_84

private noncomputable def vR06_72 : Nat :=
  fastBlock! R 23500 13 0 6 72 12 vR06_84

private theorem pR06_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 13 0 6 vR06_84 = vR06_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_72 : Nodes.pack (R.drop 72) 23500 13 0 6 0 = vR06_72 :=
  Nodes.suffix (start := 72) (count := 12) qR06_84 pR06_72

private noncomputable def vR06_60 : Nat :=
  fastBlock! R 23500 13 0 6 60 12 vR06_72

private theorem pR06_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 13 0 6 vR06_72 = vR06_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_60 : Nodes.pack (R.drop 60) 23500 13 0 6 0 = vR06_60 :=
  Nodes.suffix (start := 60) (count := 12) qR06_72 pR06_60

private noncomputable def vR06_48 : Nat :=
  fastBlock! R 23500 13 0 6 48 12 vR06_60

private theorem pR06_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 13 0 6 vR06_60 = vR06_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_48 : Nodes.pack (R.drop 48) 23500 13 0 6 0 = vR06_48 :=
  Nodes.suffix (start := 48) (count := 12) qR06_60 pR06_48

private noncomputable def vR06_36 : Nat :=
  fastBlock! R 23500 13 0 6 36 12 vR06_48

private theorem pR06_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 13 0 6 vR06_48 = vR06_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_36 : Nodes.pack (R.drop 36) 23500 13 0 6 0 = vR06_36 :=
  Nodes.suffix (start := 36) (count := 12) qR06_48 pR06_36

private noncomputable def vR06_24 : Nat :=
  fastBlock! R 23500 13 0 6 24 12 vR06_36

private theorem pR06_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 13 0 6 vR06_36 = vR06_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_24 : Nodes.pack (R.drop 24) 23500 13 0 6 0 = vR06_24 :=
  Nodes.suffix (start := 24) (count := 12) qR06_36 pR06_24

private noncomputable def vR06_12 : Nat :=
  fastBlock! R 23500 13 0 6 12 12 vR06_24

private theorem pR06_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 13 0 6 vR06_24 = vR06_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_12 : Nodes.pack (R.drop 12) 23500 13 0 6 0 = vR06_12 :=
  Nodes.suffix (start := 12) (count := 12) qR06_24 pR06_12

private noncomputable def vR06_0 : Nat :=
  fastBlock! R 23500 13 0 6 0 12 vR06_12

private theorem pR06_0 :
    Nodes.pack (R.take 12) 23500 13 0 6 vR06_12 = vR06_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR06_0 : Nodes.pack R 23500 13 0 6 0 = vR06_0 :=
  Nodes.first (count := 12) qR06_12 pR06_0

theorem verifyA06 : Nodes.widePack L 23500 13 0 6 0 = Nodes.widePack R 23500 13 0 6 0 := by
  exact (Nodes.widePack_eq L 23500 13 0 6 0).trans
    (qL06_0.trans ((show vL06_0 = vR06_0 from rfl).trans
      (qR06_0.symm.trans (Nodes.widePack_eq R 23500 13 0 6 0).symm)))

private noncomputable def vL07_228 : Nat :=
  fastBlock! L 23500 5 0 7 228 5 0

private theorem qL07_228 : Nodes.pack (L.drop 228) 23500 5 0 7 0 = vL07_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL07_216 : Nat :=
  fastBlock! L 23500 5 0 7 216 12 vL07_228

private theorem pL07_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 5 0 7 vL07_228 = vL07_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_216 : Nodes.pack (L.drop 216) 23500 5 0 7 0 = vL07_216 :=
  Nodes.suffix (start := 216) (count := 12) qL07_228 pL07_216

private noncomputable def vL07_204 : Nat :=
  fastBlock! L 23500 5 0 7 204 12 vL07_216

private theorem pL07_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 5 0 7 vL07_216 = vL07_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_204 : Nodes.pack (L.drop 204) 23500 5 0 7 0 = vL07_204 :=
  Nodes.suffix (start := 204) (count := 12) qL07_216 pL07_204

private noncomputable def vL07_192 : Nat :=
  fastBlock! L 23500 5 0 7 192 12 vL07_204

private theorem pL07_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 5 0 7 vL07_204 = vL07_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_192 : Nodes.pack (L.drop 192) 23500 5 0 7 0 = vL07_192 :=
  Nodes.suffix (start := 192) (count := 12) qL07_204 pL07_192

private noncomputable def vL07_180 : Nat :=
  fastBlock! L 23500 5 0 7 180 12 vL07_192

private theorem pL07_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 5 0 7 vL07_192 = vL07_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_180 : Nodes.pack (L.drop 180) 23500 5 0 7 0 = vL07_180 :=
  Nodes.suffix (start := 180) (count := 12) qL07_192 pL07_180

private noncomputable def vL07_168 : Nat :=
  fastBlock! L 23500 5 0 7 168 12 vL07_180

private theorem pL07_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 5 0 7 vL07_180 = vL07_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_168 : Nodes.pack (L.drop 168) 23500 5 0 7 0 = vL07_168 :=
  Nodes.suffix (start := 168) (count := 12) qL07_180 pL07_168

private noncomputable def vL07_156 : Nat :=
  fastBlock! L 23500 5 0 7 156 12 vL07_168

private theorem pL07_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 5 0 7 vL07_168 = vL07_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_156 : Nodes.pack (L.drop 156) 23500 5 0 7 0 = vL07_156 :=
  Nodes.suffix (start := 156) (count := 12) qL07_168 pL07_156

private noncomputable def vL07_144 : Nat :=
  fastBlock! L 23500 5 0 7 144 12 vL07_156

private theorem pL07_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 5 0 7 vL07_156 = vL07_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_144 : Nodes.pack (L.drop 144) 23500 5 0 7 0 = vL07_144 :=
  Nodes.suffix (start := 144) (count := 12) qL07_156 pL07_144

private noncomputable def vL07_132 : Nat :=
  fastBlock! L 23500 5 0 7 132 12 vL07_144

private theorem pL07_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 5 0 7 vL07_144 = vL07_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_132 : Nodes.pack (L.drop 132) 23500 5 0 7 0 = vL07_132 :=
  Nodes.suffix (start := 132) (count := 12) qL07_144 pL07_132

private noncomputable def vL07_120 : Nat :=
  fastBlock! L 23500 5 0 7 120 12 vL07_132

private theorem pL07_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 5 0 7 vL07_132 = vL07_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_120 : Nodes.pack (L.drop 120) 23500 5 0 7 0 = vL07_120 :=
  Nodes.suffix (start := 120) (count := 12) qL07_132 pL07_120

private noncomputable def vL07_108 : Nat :=
  fastBlock! L 23500 5 0 7 108 12 vL07_120

private theorem pL07_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 5 0 7 vL07_120 = vL07_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_108 : Nodes.pack (L.drop 108) 23500 5 0 7 0 = vL07_108 :=
  Nodes.suffix (start := 108) (count := 12) qL07_120 pL07_108

private noncomputable def vL07_96 : Nat :=
  fastBlock! L 23500 5 0 7 96 12 vL07_108

private theorem pL07_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 5 0 7 vL07_108 = vL07_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_96 : Nodes.pack (L.drop 96) 23500 5 0 7 0 = vL07_96 :=
  Nodes.suffix (start := 96) (count := 12) qL07_108 pL07_96

private noncomputable def vL07_84 : Nat :=
  fastBlock! L 23500 5 0 7 84 12 vL07_96

private theorem pL07_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 5 0 7 vL07_96 = vL07_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_84 : Nodes.pack (L.drop 84) 23500 5 0 7 0 = vL07_84 :=
  Nodes.suffix (start := 84) (count := 12) qL07_96 pL07_84

private noncomputable def vL07_72 : Nat :=
  fastBlock! L 23500 5 0 7 72 12 vL07_84

private theorem pL07_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 5 0 7 vL07_84 = vL07_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_72 : Nodes.pack (L.drop 72) 23500 5 0 7 0 = vL07_72 :=
  Nodes.suffix (start := 72) (count := 12) qL07_84 pL07_72

private noncomputable def vL07_60 : Nat :=
  fastBlock! L 23500 5 0 7 60 12 vL07_72

private theorem pL07_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 5 0 7 vL07_72 = vL07_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_60 : Nodes.pack (L.drop 60) 23500 5 0 7 0 = vL07_60 :=
  Nodes.suffix (start := 60) (count := 12) qL07_72 pL07_60

private noncomputable def vL07_48 : Nat :=
  fastBlock! L 23500 5 0 7 48 12 vL07_60

private theorem pL07_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 5 0 7 vL07_60 = vL07_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_48 : Nodes.pack (L.drop 48) 23500 5 0 7 0 = vL07_48 :=
  Nodes.suffix (start := 48) (count := 12) qL07_60 pL07_48

private noncomputable def vL07_36 : Nat :=
  fastBlock! L 23500 5 0 7 36 12 vL07_48

private theorem pL07_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 5 0 7 vL07_48 = vL07_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_36 : Nodes.pack (L.drop 36) 23500 5 0 7 0 = vL07_36 :=
  Nodes.suffix (start := 36) (count := 12) qL07_48 pL07_36

private noncomputable def vL07_24 : Nat :=
  fastBlock! L 23500 5 0 7 24 12 vL07_36

private theorem pL07_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 5 0 7 vL07_36 = vL07_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_24 : Nodes.pack (L.drop 24) 23500 5 0 7 0 = vL07_24 :=
  Nodes.suffix (start := 24) (count := 12) qL07_36 pL07_24

private noncomputable def vL07_12 : Nat :=
  fastBlock! L 23500 5 0 7 12 12 vL07_24

private theorem pL07_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 5 0 7 vL07_24 = vL07_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_12 : Nodes.pack (L.drop 12) 23500 5 0 7 0 = vL07_12 :=
  Nodes.suffix (start := 12) (count := 12) qL07_24 pL07_12

private noncomputable def vL07_0 : Nat :=
  fastBlock! L 23500 5 0 7 0 12 vL07_12

private theorem pL07_0 :
    Nodes.pack (L.take 12) 23500 5 0 7 vL07_12 = vL07_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL07_0 : Nodes.pack L 23500 5 0 7 0 = vL07_0 :=
  Nodes.first (count := 12) qL07_12 pL07_0

private noncomputable def vR07_228 : Nat :=
  fastBlock! R 23500 5 0 7 228 5 0

private theorem qR07_228 : Nodes.pack (R.drop 228) 23500 5 0 7 0 = vR07_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR07_216 : Nat :=
  fastBlock! R 23500 5 0 7 216 12 vR07_228

private theorem pR07_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 5 0 7 vR07_228 = vR07_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_216 : Nodes.pack (R.drop 216) 23500 5 0 7 0 = vR07_216 :=
  Nodes.suffix (start := 216) (count := 12) qR07_228 pR07_216

private noncomputable def vR07_204 : Nat :=
  fastBlock! R 23500 5 0 7 204 12 vR07_216

private theorem pR07_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 5 0 7 vR07_216 = vR07_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_204 : Nodes.pack (R.drop 204) 23500 5 0 7 0 = vR07_204 :=
  Nodes.suffix (start := 204) (count := 12) qR07_216 pR07_204

private noncomputable def vR07_192 : Nat :=
  fastBlock! R 23500 5 0 7 192 12 vR07_204

private theorem pR07_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 5 0 7 vR07_204 = vR07_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_192 : Nodes.pack (R.drop 192) 23500 5 0 7 0 = vR07_192 :=
  Nodes.suffix (start := 192) (count := 12) qR07_204 pR07_192

private noncomputable def vR07_180 : Nat :=
  fastBlock! R 23500 5 0 7 180 12 vR07_192

private theorem pR07_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 5 0 7 vR07_192 = vR07_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_180 : Nodes.pack (R.drop 180) 23500 5 0 7 0 = vR07_180 :=
  Nodes.suffix (start := 180) (count := 12) qR07_192 pR07_180

private noncomputable def vR07_168 : Nat :=
  fastBlock! R 23500 5 0 7 168 12 vR07_180

private theorem pR07_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 5 0 7 vR07_180 = vR07_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_168 : Nodes.pack (R.drop 168) 23500 5 0 7 0 = vR07_168 :=
  Nodes.suffix (start := 168) (count := 12) qR07_180 pR07_168

private noncomputable def vR07_156 : Nat :=
  fastBlock! R 23500 5 0 7 156 12 vR07_168

private theorem pR07_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 5 0 7 vR07_168 = vR07_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_156 : Nodes.pack (R.drop 156) 23500 5 0 7 0 = vR07_156 :=
  Nodes.suffix (start := 156) (count := 12) qR07_168 pR07_156

private noncomputable def vR07_144 : Nat :=
  fastBlock! R 23500 5 0 7 144 12 vR07_156

private theorem pR07_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 5 0 7 vR07_156 = vR07_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_144 : Nodes.pack (R.drop 144) 23500 5 0 7 0 = vR07_144 :=
  Nodes.suffix (start := 144) (count := 12) qR07_156 pR07_144

private noncomputable def vR07_132 : Nat :=
  fastBlock! R 23500 5 0 7 132 12 vR07_144

private theorem pR07_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 5 0 7 vR07_144 = vR07_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_132 : Nodes.pack (R.drop 132) 23500 5 0 7 0 = vR07_132 :=
  Nodes.suffix (start := 132) (count := 12) qR07_144 pR07_132

private noncomputable def vR07_120 : Nat :=
  fastBlock! R 23500 5 0 7 120 12 vR07_132

private theorem pR07_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 5 0 7 vR07_132 = vR07_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_120 : Nodes.pack (R.drop 120) 23500 5 0 7 0 = vR07_120 :=
  Nodes.suffix (start := 120) (count := 12) qR07_132 pR07_120

private noncomputable def vR07_108 : Nat :=
  fastBlock! R 23500 5 0 7 108 12 vR07_120

private theorem pR07_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 5 0 7 vR07_120 = vR07_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_108 : Nodes.pack (R.drop 108) 23500 5 0 7 0 = vR07_108 :=
  Nodes.suffix (start := 108) (count := 12) qR07_120 pR07_108

private noncomputable def vR07_96 : Nat :=
  fastBlock! R 23500 5 0 7 96 12 vR07_108

private theorem pR07_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 5 0 7 vR07_108 = vR07_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_96 : Nodes.pack (R.drop 96) 23500 5 0 7 0 = vR07_96 :=
  Nodes.suffix (start := 96) (count := 12) qR07_108 pR07_96

private noncomputable def vR07_84 : Nat :=
  fastBlock! R 23500 5 0 7 84 12 vR07_96

private theorem pR07_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 5 0 7 vR07_96 = vR07_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_84 : Nodes.pack (R.drop 84) 23500 5 0 7 0 = vR07_84 :=
  Nodes.suffix (start := 84) (count := 12) qR07_96 pR07_84

private noncomputable def vR07_72 : Nat :=
  fastBlock! R 23500 5 0 7 72 12 vR07_84

private theorem pR07_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 5 0 7 vR07_84 = vR07_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_72 : Nodes.pack (R.drop 72) 23500 5 0 7 0 = vR07_72 :=
  Nodes.suffix (start := 72) (count := 12) qR07_84 pR07_72

private noncomputable def vR07_60 : Nat :=
  fastBlock! R 23500 5 0 7 60 12 vR07_72

private theorem pR07_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 5 0 7 vR07_72 = vR07_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_60 : Nodes.pack (R.drop 60) 23500 5 0 7 0 = vR07_60 :=
  Nodes.suffix (start := 60) (count := 12) qR07_72 pR07_60

private noncomputable def vR07_48 : Nat :=
  fastBlock! R 23500 5 0 7 48 12 vR07_60

private theorem pR07_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 5 0 7 vR07_60 = vR07_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_48 : Nodes.pack (R.drop 48) 23500 5 0 7 0 = vR07_48 :=
  Nodes.suffix (start := 48) (count := 12) qR07_60 pR07_48

private noncomputable def vR07_36 : Nat :=
  fastBlock! R 23500 5 0 7 36 12 vR07_48

private theorem pR07_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 5 0 7 vR07_48 = vR07_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_36 : Nodes.pack (R.drop 36) 23500 5 0 7 0 = vR07_36 :=
  Nodes.suffix (start := 36) (count := 12) qR07_48 pR07_36

private noncomputable def vR07_24 : Nat :=
  fastBlock! R 23500 5 0 7 24 12 vR07_36

private theorem pR07_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 5 0 7 vR07_36 = vR07_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_24 : Nodes.pack (R.drop 24) 23500 5 0 7 0 = vR07_24 :=
  Nodes.suffix (start := 24) (count := 12) qR07_36 pR07_24

private noncomputable def vR07_12 : Nat :=
  fastBlock! R 23500 5 0 7 12 12 vR07_24

private theorem pR07_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 5 0 7 vR07_24 = vR07_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_12 : Nodes.pack (R.drop 12) 23500 5 0 7 0 = vR07_12 :=
  Nodes.suffix (start := 12) (count := 12) qR07_24 pR07_12

private noncomputable def vR07_0 : Nat :=
  fastBlock! R 23500 5 0 7 0 12 vR07_12

private theorem pR07_0 :
    Nodes.pack (R.take 12) 23500 5 0 7 vR07_12 = vR07_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR07_0 : Nodes.pack R 23500 5 0 7 0 = vR07_0 :=
  Nodes.first (count := 12) qR07_12 pR07_0

theorem verifyA07 : Nodes.widePack L 23500 5 0 7 0 = Nodes.widePack R 23500 5 0 7 0 := by
  exact (Nodes.widePack_eq L 23500 5 0 7 0).trans
    (qL07_0.trans ((show vL07_0 = vR07_0 from rfl).trans
      (qR07_0.symm.trans (Nodes.widePack_eq R 23500 5 0 7 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
