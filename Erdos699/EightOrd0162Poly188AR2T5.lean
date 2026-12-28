module

public import Erdos699.EightOrd0162Poly188AData

/-!
# Taylor check at (2, 5) for form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL25_184 : Nat :=
  fastBlock! L 11946 30 2 5 184 5 0

private theorem qL25_184 : Nodes.pack (L.drop 184) 11946 30 2 5 0 = vL25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL25_176 : Nat :=
  fastBlock! L 11946 30 2 5 176 8 vL25_184

private theorem pL25_176 :
    Nodes.pack ((L.drop 176).take 8) 11946 30 2 5 vL25_184 = vL25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_176 : Nodes.pack (L.drop 176) 11946 30 2 5 0 = vL25_176 :=
  Nodes.suffix (start := 176) (count := 8) qL25_184 pL25_176

private noncomputable def vL25_168 : Nat :=
  fastBlock! L 11946 30 2 5 168 8 vL25_176

private theorem pL25_168 :
    Nodes.pack ((L.drop 168).take 8) 11946 30 2 5 vL25_176 = vL25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_168 : Nodes.pack (L.drop 168) 11946 30 2 5 0 = vL25_168 :=
  Nodes.suffix (start := 168) (count := 8) qL25_176 pL25_168

private noncomputable def vL25_160 : Nat :=
  fastBlock! L 11946 30 2 5 160 8 vL25_168

private theorem pL25_160 :
    Nodes.pack ((L.drop 160).take 8) 11946 30 2 5 vL25_168 = vL25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_160 : Nodes.pack (L.drop 160) 11946 30 2 5 0 = vL25_160 :=
  Nodes.suffix (start := 160) (count := 8) qL25_168 pL25_160

private noncomputable def vL25_152 : Nat :=
  fastBlock! L 11946 30 2 5 152 8 vL25_160

private theorem pL25_152 :
    Nodes.pack ((L.drop 152).take 8) 11946 30 2 5 vL25_160 = vL25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_152 : Nodes.pack (L.drop 152) 11946 30 2 5 0 = vL25_152 :=
  Nodes.suffix (start := 152) (count := 8) qL25_160 pL25_152

private noncomputable def vL25_144 : Nat :=
  fastBlock! L 11946 30 2 5 144 8 vL25_152

private theorem pL25_144 :
    Nodes.pack ((L.drop 144).take 8) 11946 30 2 5 vL25_152 = vL25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_144 : Nodes.pack (L.drop 144) 11946 30 2 5 0 = vL25_144 :=
  Nodes.suffix (start := 144) (count := 8) qL25_152 pL25_144

private noncomputable def vL25_136 : Nat :=
  fastBlock! L 11946 30 2 5 136 8 vL25_144

private theorem pL25_136 :
    Nodes.pack ((L.drop 136).take 8) 11946 30 2 5 vL25_144 = vL25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_136 : Nodes.pack (L.drop 136) 11946 30 2 5 0 = vL25_136 :=
  Nodes.suffix (start := 136) (count := 8) qL25_144 pL25_136

private noncomputable def vL25_128 : Nat :=
  fastBlock! L 11946 30 2 5 128 8 vL25_136

private theorem pL25_128 :
    Nodes.pack ((L.drop 128).take 8) 11946 30 2 5 vL25_136 = vL25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_128 : Nodes.pack (L.drop 128) 11946 30 2 5 0 = vL25_128 :=
  Nodes.suffix (start := 128) (count := 8) qL25_136 pL25_128

private noncomputable def vL25_120 : Nat :=
  fastBlock! L 11946 30 2 5 120 8 vL25_128

private theorem pL25_120 :
    Nodes.pack ((L.drop 120).take 8) 11946 30 2 5 vL25_128 = vL25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_120 : Nodes.pack (L.drop 120) 11946 30 2 5 0 = vL25_120 :=
  Nodes.suffix (start := 120) (count := 8) qL25_128 pL25_120

private noncomputable def vL25_112 : Nat :=
  fastBlock! L 11946 30 2 5 112 8 vL25_120

private theorem pL25_112 :
    Nodes.pack ((L.drop 112).take 8) 11946 30 2 5 vL25_120 = vL25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_112 : Nodes.pack (L.drop 112) 11946 30 2 5 0 = vL25_112 :=
  Nodes.suffix (start := 112) (count := 8) qL25_120 pL25_112

private noncomputable def vL25_104 : Nat :=
  fastBlock! L 11946 30 2 5 104 8 vL25_112

private theorem pL25_104 :
    Nodes.pack ((L.drop 104).take 8) 11946 30 2 5 vL25_112 = vL25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_104 : Nodes.pack (L.drop 104) 11946 30 2 5 0 = vL25_104 :=
  Nodes.suffix (start := 104) (count := 8) qL25_112 pL25_104

private noncomputable def vL25_96 : Nat :=
  fastBlock! L 11946 30 2 5 96 8 vL25_104

private theorem pL25_96 :
    Nodes.pack ((L.drop 96).take 8) 11946 30 2 5 vL25_104 = vL25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_96 : Nodes.pack (L.drop 96) 11946 30 2 5 0 = vL25_96 :=
  Nodes.suffix (start := 96) (count := 8) qL25_104 pL25_96

private noncomputable def vL25_88 : Nat :=
  fastBlock! L 11946 30 2 5 88 8 vL25_96

private theorem pL25_88 :
    Nodes.pack ((L.drop 88).take 8) 11946 30 2 5 vL25_96 = vL25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_88 : Nodes.pack (L.drop 88) 11946 30 2 5 0 = vL25_88 :=
  Nodes.suffix (start := 88) (count := 8) qL25_96 pL25_88

private noncomputable def vL25_80 : Nat :=
  fastBlock! L 11946 30 2 5 80 8 vL25_88

private theorem pL25_80 :
    Nodes.pack ((L.drop 80).take 8) 11946 30 2 5 vL25_88 = vL25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_80 : Nodes.pack (L.drop 80) 11946 30 2 5 0 = vL25_80 :=
  Nodes.suffix (start := 80) (count := 8) qL25_88 pL25_80

private noncomputable def vL25_72 : Nat :=
  fastBlock! L 11946 30 2 5 72 8 vL25_80

private theorem pL25_72 :
    Nodes.pack ((L.drop 72).take 8) 11946 30 2 5 vL25_80 = vL25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_72 : Nodes.pack (L.drop 72) 11946 30 2 5 0 = vL25_72 :=
  Nodes.suffix (start := 72) (count := 8) qL25_80 pL25_72

private noncomputable def vL25_64 : Nat :=
  fastBlock! L 11946 30 2 5 64 8 vL25_72

private theorem pL25_64 :
    Nodes.pack ((L.drop 64).take 8) 11946 30 2 5 vL25_72 = vL25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_64 : Nodes.pack (L.drop 64) 11946 30 2 5 0 = vL25_64 :=
  Nodes.suffix (start := 64) (count := 8) qL25_72 pL25_64

private noncomputable def vL25_56 : Nat :=
  fastBlock! L 11946 30 2 5 56 8 vL25_64

private theorem pL25_56 :
    Nodes.pack ((L.drop 56).take 8) 11946 30 2 5 vL25_64 = vL25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_56 : Nodes.pack (L.drop 56) 11946 30 2 5 0 = vL25_56 :=
  Nodes.suffix (start := 56) (count := 8) qL25_64 pL25_56

private noncomputable def vL25_48 : Nat :=
  fastBlock! L 11946 30 2 5 48 8 vL25_56

private theorem pL25_48 :
    Nodes.pack ((L.drop 48).take 8) 11946 30 2 5 vL25_56 = vL25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_48 : Nodes.pack (L.drop 48) 11946 30 2 5 0 = vL25_48 :=
  Nodes.suffix (start := 48) (count := 8) qL25_56 pL25_48

private noncomputable def vL25_40 : Nat :=
  fastBlock! L 11946 30 2 5 40 8 vL25_48

private theorem pL25_40 :
    Nodes.pack ((L.drop 40).take 8) 11946 30 2 5 vL25_48 = vL25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_40 : Nodes.pack (L.drop 40) 11946 30 2 5 0 = vL25_40 :=
  Nodes.suffix (start := 40) (count := 8) qL25_48 pL25_40

private noncomputable def vL25_32 : Nat :=
  fastBlock! L 11946 30 2 5 32 8 vL25_40

private theorem pL25_32 :
    Nodes.pack ((L.drop 32).take 8) 11946 30 2 5 vL25_40 = vL25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_32 : Nodes.pack (L.drop 32) 11946 30 2 5 0 = vL25_32 :=
  Nodes.suffix (start := 32) (count := 8) qL25_40 pL25_32

private noncomputable def vL25_24 : Nat :=
  fastBlock! L 11946 30 2 5 24 8 vL25_32

private theorem pL25_24 :
    Nodes.pack ((L.drop 24).take 8) 11946 30 2 5 vL25_32 = vL25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_24 : Nodes.pack (L.drop 24) 11946 30 2 5 0 = vL25_24 :=
  Nodes.suffix (start := 24) (count := 8) qL25_32 pL25_24

private noncomputable def vL25_16 : Nat :=
  fastBlock! L 11946 30 2 5 16 8 vL25_24

private theorem pL25_16 :
    Nodes.pack ((L.drop 16).take 8) 11946 30 2 5 vL25_24 = vL25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_16 : Nodes.pack (L.drop 16) 11946 30 2 5 0 = vL25_16 :=
  Nodes.suffix (start := 16) (count := 8) qL25_24 pL25_16

private noncomputable def vL25_8 : Nat :=
  fastBlock! L 11946 30 2 5 8 8 vL25_16

private theorem pL25_8 :
    Nodes.pack ((L.drop 8).take 8) 11946 30 2 5 vL25_16 = vL25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_8 : Nodes.pack (L.drop 8) 11946 30 2 5 0 = vL25_8 :=
  Nodes.suffix (start := 8) (count := 8) qL25_16 pL25_8

private noncomputable def vL25_0 : Nat :=
  fastBlock! L 11946 30 2 5 0 8 vL25_8

private theorem pL25_0 :
    Nodes.pack (L.take 8) 11946 30 2 5 vL25_8 = vL25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL25_0 : Nodes.pack L 11946 30 2 5 0 = vL25_0 :=
  Nodes.first (count := 8) qL25_8 pL25_0

private noncomputable def vR25_184 : Nat :=
  fastBlock! R 11946 30 2 5 184 5 0

private theorem qR25_184 : Nodes.pack (R.drop 184) 11946 30 2 5 0 = vR25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR25_176 : Nat :=
  fastBlock! R 11946 30 2 5 176 8 vR25_184

private theorem pR25_176 :
    Nodes.pack ((R.drop 176).take 8) 11946 30 2 5 vR25_184 = vR25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_176 : Nodes.pack (R.drop 176) 11946 30 2 5 0 = vR25_176 :=
  Nodes.suffix (start := 176) (count := 8) qR25_184 pR25_176

private noncomputable def vR25_168 : Nat :=
  fastBlock! R 11946 30 2 5 168 8 vR25_176

private theorem pR25_168 :
    Nodes.pack ((R.drop 168).take 8) 11946 30 2 5 vR25_176 = vR25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_168 : Nodes.pack (R.drop 168) 11946 30 2 5 0 = vR25_168 :=
  Nodes.suffix (start := 168) (count := 8) qR25_176 pR25_168

private noncomputable def vR25_160 : Nat :=
  fastBlock! R 11946 30 2 5 160 8 vR25_168

private theorem pR25_160 :
    Nodes.pack ((R.drop 160).take 8) 11946 30 2 5 vR25_168 = vR25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_160 : Nodes.pack (R.drop 160) 11946 30 2 5 0 = vR25_160 :=
  Nodes.suffix (start := 160) (count := 8) qR25_168 pR25_160

private noncomputable def vR25_152 : Nat :=
  fastBlock! R 11946 30 2 5 152 8 vR25_160

private theorem pR25_152 :
    Nodes.pack ((R.drop 152).take 8) 11946 30 2 5 vR25_160 = vR25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_152 : Nodes.pack (R.drop 152) 11946 30 2 5 0 = vR25_152 :=
  Nodes.suffix (start := 152) (count := 8) qR25_160 pR25_152

private noncomputable def vR25_144 : Nat :=
  fastBlock! R 11946 30 2 5 144 8 vR25_152

private theorem pR25_144 :
    Nodes.pack ((R.drop 144).take 8) 11946 30 2 5 vR25_152 = vR25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_144 : Nodes.pack (R.drop 144) 11946 30 2 5 0 = vR25_144 :=
  Nodes.suffix (start := 144) (count := 8) qR25_152 pR25_144

private noncomputable def vR25_136 : Nat :=
  fastBlock! R 11946 30 2 5 136 8 vR25_144

private theorem pR25_136 :
    Nodes.pack ((R.drop 136).take 8) 11946 30 2 5 vR25_144 = vR25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_136 : Nodes.pack (R.drop 136) 11946 30 2 5 0 = vR25_136 :=
  Nodes.suffix (start := 136) (count := 8) qR25_144 pR25_136

private noncomputable def vR25_128 : Nat :=
  fastBlock! R 11946 30 2 5 128 8 vR25_136

private theorem pR25_128 :
    Nodes.pack ((R.drop 128).take 8) 11946 30 2 5 vR25_136 = vR25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_128 : Nodes.pack (R.drop 128) 11946 30 2 5 0 = vR25_128 :=
  Nodes.suffix (start := 128) (count := 8) qR25_136 pR25_128

private noncomputable def vR25_120 : Nat :=
  fastBlock! R 11946 30 2 5 120 8 vR25_128

private theorem pR25_120 :
    Nodes.pack ((R.drop 120).take 8) 11946 30 2 5 vR25_128 = vR25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_120 : Nodes.pack (R.drop 120) 11946 30 2 5 0 = vR25_120 :=
  Nodes.suffix (start := 120) (count := 8) qR25_128 pR25_120

private noncomputable def vR25_112 : Nat :=
  fastBlock! R 11946 30 2 5 112 8 vR25_120

private theorem pR25_112 :
    Nodes.pack ((R.drop 112).take 8) 11946 30 2 5 vR25_120 = vR25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_112 : Nodes.pack (R.drop 112) 11946 30 2 5 0 = vR25_112 :=
  Nodes.suffix (start := 112) (count := 8) qR25_120 pR25_112

private noncomputable def vR25_104 : Nat :=
  fastBlock! R 11946 30 2 5 104 8 vR25_112

private theorem pR25_104 :
    Nodes.pack ((R.drop 104).take 8) 11946 30 2 5 vR25_112 = vR25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_104 : Nodes.pack (R.drop 104) 11946 30 2 5 0 = vR25_104 :=
  Nodes.suffix (start := 104) (count := 8) qR25_112 pR25_104

private noncomputable def vR25_96 : Nat :=
  fastBlock! R 11946 30 2 5 96 8 vR25_104

private theorem pR25_96 :
    Nodes.pack ((R.drop 96).take 8) 11946 30 2 5 vR25_104 = vR25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_96 : Nodes.pack (R.drop 96) 11946 30 2 5 0 = vR25_96 :=
  Nodes.suffix (start := 96) (count := 8) qR25_104 pR25_96

private noncomputable def vR25_88 : Nat :=
  fastBlock! R 11946 30 2 5 88 8 vR25_96

private theorem pR25_88 :
    Nodes.pack ((R.drop 88).take 8) 11946 30 2 5 vR25_96 = vR25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_88 : Nodes.pack (R.drop 88) 11946 30 2 5 0 = vR25_88 :=
  Nodes.suffix (start := 88) (count := 8) qR25_96 pR25_88

private noncomputable def vR25_80 : Nat :=
  fastBlock! R 11946 30 2 5 80 8 vR25_88

private theorem pR25_80 :
    Nodes.pack ((R.drop 80).take 8) 11946 30 2 5 vR25_88 = vR25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_80 : Nodes.pack (R.drop 80) 11946 30 2 5 0 = vR25_80 :=
  Nodes.suffix (start := 80) (count := 8) qR25_88 pR25_80

private noncomputable def vR25_72 : Nat :=
  fastBlock! R 11946 30 2 5 72 8 vR25_80

private theorem pR25_72 :
    Nodes.pack ((R.drop 72).take 8) 11946 30 2 5 vR25_80 = vR25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_72 : Nodes.pack (R.drop 72) 11946 30 2 5 0 = vR25_72 :=
  Nodes.suffix (start := 72) (count := 8) qR25_80 pR25_72

private noncomputable def vR25_64 : Nat :=
  fastBlock! R 11946 30 2 5 64 8 vR25_72

private theorem pR25_64 :
    Nodes.pack ((R.drop 64).take 8) 11946 30 2 5 vR25_72 = vR25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_64 : Nodes.pack (R.drop 64) 11946 30 2 5 0 = vR25_64 :=
  Nodes.suffix (start := 64) (count := 8) qR25_72 pR25_64

private noncomputable def vR25_56 : Nat :=
  fastBlock! R 11946 30 2 5 56 8 vR25_64

private theorem pR25_56 :
    Nodes.pack ((R.drop 56).take 8) 11946 30 2 5 vR25_64 = vR25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_56 : Nodes.pack (R.drop 56) 11946 30 2 5 0 = vR25_56 :=
  Nodes.suffix (start := 56) (count := 8) qR25_64 pR25_56

private noncomputable def vR25_48 : Nat :=
  fastBlock! R 11946 30 2 5 48 8 vR25_56

private theorem pR25_48 :
    Nodes.pack ((R.drop 48).take 8) 11946 30 2 5 vR25_56 = vR25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_48 : Nodes.pack (R.drop 48) 11946 30 2 5 0 = vR25_48 :=
  Nodes.suffix (start := 48) (count := 8) qR25_56 pR25_48

private noncomputable def vR25_40 : Nat :=
  fastBlock! R 11946 30 2 5 40 8 vR25_48

private theorem pR25_40 :
    Nodes.pack ((R.drop 40).take 8) 11946 30 2 5 vR25_48 = vR25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_40 : Nodes.pack (R.drop 40) 11946 30 2 5 0 = vR25_40 :=
  Nodes.suffix (start := 40) (count := 8) qR25_48 pR25_40

private noncomputable def vR25_32 : Nat :=
  fastBlock! R 11946 30 2 5 32 8 vR25_40

private theorem pR25_32 :
    Nodes.pack ((R.drop 32).take 8) 11946 30 2 5 vR25_40 = vR25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_32 : Nodes.pack (R.drop 32) 11946 30 2 5 0 = vR25_32 :=
  Nodes.suffix (start := 32) (count := 8) qR25_40 pR25_32

private noncomputable def vR25_24 : Nat :=
  fastBlock! R 11946 30 2 5 24 8 vR25_32

private theorem pR25_24 :
    Nodes.pack ((R.drop 24).take 8) 11946 30 2 5 vR25_32 = vR25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_24 : Nodes.pack (R.drop 24) 11946 30 2 5 0 = vR25_24 :=
  Nodes.suffix (start := 24) (count := 8) qR25_32 pR25_24

private noncomputable def vR25_16 : Nat :=
  fastBlock! R 11946 30 2 5 16 8 vR25_24

private theorem pR25_16 :
    Nodes.pack ((R.drop 16).take 8) 11946 30 2 5 vR25_24 = vR25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_16 : Nodes.pack (R.drop 16) 11946 30 2 5 0 = vR25_16 :=
  Nodes.suffix (start := 16) (count := 8) qR25_24 pR25_16

private noncomputable def vR25_8 : Nat :=
  fastBlock! R 11946 30 2 5 8 8 vR25_16

private theorem pR25_8 :
    Nodes.pack ((R.drop 8).take 8) 11946 30 2 5 vR25_16 = vR25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_8 : Nodes.pack (R.drop 8) 11946 30 2 5 0 = vR25_8 :=
  Nodes.suffix (start := 8) (count := 8) qR25_16 pR25_8

private noncomputable def vR25_0 : Nat :=
  fastBlock! R 11946 30 2 5 0 8 vR25_8

private theorem pR25_0 :
    Nodes.pack (R.take 8) 11946 30 2 5 vR25_8 = vR25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR25_0 : Nodes.pack R 11946 30 2 5 0 = vR25_0 :=
  Nodes.first (count := 8) qR25_8 pR25_0

theorem verifyA25 : Nodes.widePack L 11946 30 2 5 0 = Nodes.widePack R 11946 30 2 5 0 := by
  exact (Nodes.widePack_eq L 11946 30 2 5 0).trans
    (qL25_0.trans ((show vL25_0 = vR25_0 from rfl).trans
      (qR25_0.symm.trans (Nodes.widePack_eq R 11946 30 2 5 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
