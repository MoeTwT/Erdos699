module

public import Erdos699.EightOrd0143Poly232AR1T4
public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232AData

/-!
# Smaller Taylor checks for first coordinate 1, form A
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL12_228 : Nat :=
  fastBlock! L 23500 13 1 2 228 5 0

private theorem qL12_228 : Nodes.pack (L.drop 228) 23500 13 1 2 0 = vL12_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL12_216 : Nat :=
  fastBlock! L 23500 13 1 2 216 12 vL12_228

private theorem pL12_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 13 1 2 vL12_228 = vL12_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_216 : Nodes.pack (L.drop 216) 23500 13 1 2 0 = vL12_216 :=
  Nodes.suffix (start := 216) (count := 12) qL12_228 pL12_216

private noncomputable def vL12_204 : Nat :=
  fastBlock! L 23500 13 1 2 204 12 vL12_216

private theorem pL12_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 13 1 2 vL12_216 = vL12_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_204 : Nodes.pack (L.drop 204) 23500 13 1 2 0 = vL12_204 :=
  Nodes.suffix (start := 204) (count := 12) qL12_216 pL12_204

private noncomputable def vL12_192 : Nat :=
  fastBlock! L 23500 13 1 2 192 12 vL12_204

private theorem pL12_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 13 1 2 vL12_204 = vL12_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_192 : Nodes.pack (L.drop 192) 23500 13 1 2 0 = vL12_192 :=
  Nodes.suffix (start := 192) (count := 12) qL12_204 pL12_192

private noncomputable def vL12_180 : Nat :=
  fastBlock! L 23500 13 1 2 180 12 vL12_192

private theorem pL12_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 13 1 2 vL12_192 = vL12_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_180 : Nodes.pack (L.drop 180) 23500 13 1 2 0 = vL12_180 :=
  Nodes.suffix (start := 180) (count := 12) qL12_192 pL12_180

private noncomputable def vL12_168 : Nat :=
  fastBlock! L 23500 13 1 2 168 12 vL12_180

private theorem pL12_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 13 1 2 vL12_180 = vL12_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_168 : Nodes.pack (L.drop 168) 23500 13 1 2 0 = vL12_168 :=
  Nodes.suffix (start := 168) (count := 12) qL12_180 pL12_168

private noncomputable def vL12_156 : Nat :=
  fastBlock! L 23500 13 1 2 156 12 vL12_168

private theorem pL12_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 13 1 2 vL12_168 = vL12_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_156 : Nodes.pack (L.drop 156) 23500 13 1 2 0 = vL12_156 :=
  Nodes.suffix (start := 156) (count := 12) qL12_168 pL12_156

private noncomputable def vL12_144 : Nat :=
  fastBlock! L 23500 13 1 2 144 12 vL12_156

private theorem pL12_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 13 1 2 vL12_156 = vL12_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_144 : Nodes.pack (L.drop 144) 23500 13 1 2 0 = vL12_144 :=
  Nodes.suffix (start := 144) (count := 12) qL12_156 pL12_144

private noncomputable def vL12_132 : Nat :=
  fastBlock! L 23500 13 1 2 132 12 vL12_144

private theorem pL12_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 13 1 2 vL12_144 = vL12_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_132 : Nodes.pack (L.drop 132) 23500 13 1 2 0 = vL12_132 :=
  Nodes.suffix (start := 132) (count := 12) qL12_144 pL12_132

private noncomputable def vL12_120 : Nat :=
  fastBlock! L 23500 13 1 2 120 12 vL12_132

private theorem pL12_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 13 1 2 vL12_132 = vL12_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_120 : Nodes.pack (L.drop 120) 23500 13 1 2 0 = vL12_120 :=
  Nodes.suffix (start := 120) (count := 12) qL12_132 pL12_120

private noncomputable def vL12_108 : Nat :=
  fastBlock! L 23500 13 1 2 108 12 vL12_120

private theorem pL12_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 13 1 2 vL12_120 = vL12_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_108 : Nodes.pack (L.drop 108) 23500 13 1 2 0 = vL12_108 :=
  Nodes.suffix (start := 108) (count := 12) qL12_120 pL12_108

private noncomputable def vL12_96 : Nat :=
  fastBlock! L 23500 13 1 2 96 12 vL12_108

private theorem pL12_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 13 1 2 vL12_108 = vL12_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_96 : Nodes.pack (L.drop 96) 23500 13 1 2 0 = vL12_96 :=
  Nodes.suffix (start := 96) (count := 12) qL12_108 pL12_96

private noncomputable def vL12_84 : Nat :=
  fastBlock! L 23500 13 1 2 84 12 vL12_96

private theorem pL12_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 13 1 2 vL12_96 = vL12_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_84 : Nodes.pack (L.drop 84) 23500 13 1 2 0 = vL12_84 :=
  Nodes.suffix (start := 84) (count := 12) qL12_96 pL12_84

private noncomputable def vL12_72 : Nat :=
  fastBlock! L 23500 13 1 2 72 12 vL12_84

private theorem pL12_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 13 1 2 vL12_84 = vL12_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_72 : Nodes.pack (L.drop 72) 23500 13 1 2 0 = vL12_72 :=
  Nodes.suffix (start := 72) (count := 12) qL12_84 pL12_72

private noncomputable def vL12_60 : Nat :=
  fastBlock! L 23500 13 1 2 60 12 vL12_72

private theorem pL12_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 13 1 2 vL12_72 = vL12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_60 : Nodes.pack (L.drop 60) 23500 13 1 2 0 = vL12_60 :=
  Nodes.suffix (start := 60) (count := 12) qL12_72 pL12_60

private noncomputable def vL12_48 : Nat :=
  fastBlock! L 23500 13 1 2 48 12 vL12_60

private theorem pL12_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 13 1 2 vL12_60 = vL12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_48 : Nodes.pack (L.drop 48) 23500 13 1 2 0 = vL12_48 :=
  Nodes.suffix (start := 48) (count := 12) qL12_60 pL12_48

private noncomputable def vL12_36 : Nat :=
  fastBlock! L 23500 13 1 2 36 12 vL12_48

private theorem pL12_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 13 1 2 vL12_48 = vL12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_36 : Nodes.pack (L.drop 36) 23500 13 1 2 0 = vL12_36 :=
  Nodes.suffix (start := 36) (count := 12) qL12_48 pL12_36

private noncomputable def vL12_24 : Nat :=
  fastBlock! L 23500 13 1 2 24 12 vL12_36

private theorem pL12_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 13 1 2 vL12_36 = vL12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_24 : Nodes.pack (L.drop 24) 23500 13 1 2 0 = vL12_24 :=
  Nodes.suffix (start := 24) (count := 12) qL12_36 pL12_24

private noncomputable def vL12_12 : Nat :=
  fastBlock! L 23500 13 1 2 12 12 vL12_24

private theorem pL12_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 13 1 2 vL12_24 = vL12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_12 : Nodes.pack (L.drop 12) 23500 13 1 2 0 = vL12_12 :=
  Nodes.suffix (start := 12) (count := 12) qL12_24 pL12_12

private noncomputable def vL12_0 : Nat :=
  fastBlock! L 23500 13 1 2 0 12 vL12_12

private theorem pL12_0 :
    Nodes.pack (L.take 12) 23500 13 1 2 vL12_12 = vL12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_0 : Nodes.pack L 23500 13 1 2 0 = vL12_0 :=
  Nodes.first (count := 12) qL12_12 pL12_0

private noncomputable def vR12_228 : Nat :=
  fastBlock! R 23500 13 1 2 228 5 0

private theorem qR12_228 : Nodes.pack (R.drop 228) 23500 13 1 2 0 = vR12_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR12_216 : Nat :=
  fastBlock! R 23500 13 1 2 216 12 vR12_228

private theorem pR12_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 13 1 2 vR12_228 = vR12_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_216 : Nodes.pack (R.drop 216) 23500 13 1 2 0 = vR12_216 :=
  Nodes.suffix (start := 216) (count := 12) qR12_228 pR12_216

private noncomputable def vR12_204 : Nat :=
  fastBlock! R 23500 13 1 2 204 12 vR12_216

private theorem pR12_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 13 1 2 vR12_216 = vR12_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_204 : Nodes.pack (R.drop 204) 23500 13 1 2 0 = vR12_204 :=
  Nodes.suffix (start := 204) (count := 12) qR12_216 pR12_204

private noncomputable def vR12_192 : Nat :=
  fastBlock! R 23500 13 1 2 192 12 vR12_204

private theorem pR12_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 13 1 2 vR12_204 = vR12_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_192 : Nodes.pack (R.drop 192) 23500 13 1 2 0 = vR12_192 :=
  Nodes.suffix (start := 192) (count := 12) qR12_204 pR12_192

private noncomputable def vR12_180 : Nat :=
  fastBlock! R 23500 13 1 2 180 12 vR12_192

private theorem pR12_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 13 1 2 vR12_192 = vR12_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_180 : Nodes.pack (R.drop 180) 23500 13 1 2 0 = vR12_180 :=
  Nodes.suffix (start := 180) (count := 12) qR12_192 pR12_180

private noncomputable def vR12_168 : Nat :=
  fastBlock! R 23500 13 1 2 168 12 vR12_180

private theorem pR12_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 13 1 2 vR12_180 = vR12_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_168 : Nodes.pack (R.drop 168) 23500 13 1 2 0 = vR12_168 :=
  Nodes.suffix (start := 168) (count := 12) qR12_180 pR12_168

private noncomputable def vR12_156 : Nat :=
  fastBlock! R 23500 13 1 2 156 12 vR12_168

private theorem pR12_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 13 1 2 vR12_168 = vR12_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_156 : Nodes.pack (R.drop 156) 23500 13 1 2 0 = vR12_156 :=
  Nodes.suffix (start := 156) (count := 12) qR12_168 pR12_156

private noncomputable def vR12_144 : Nat :=
  fastBlock! R 23500 13 1 2 144 12 vR12_156

private theorem pR12_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 13 1 2 vR12_156 = vR12_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_144 : Nodes.pack (R.drop 144) 23500 13 1 2 0 = vR12_144 :=
  Nodes.suffix (start := 144) (count := 12) qR12_156 pR12_144

private noncomputable def vR12_132 : Nat :=
  fastBlock! R 23500 13 1 2 132 12 vR12_144

private theorem pR12_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 13 1 2 vR12_144 = vR12_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_132 : Nodes.pack (R.drop 132) 23500 13 1 2 0 = vR12_132 :=
  Nodes.suffix (start := 132) (count := 12) qR12_144 pR12_132

private noncomputable def vR12_120 : Nat :=
  fastBlock! R 23500 13 1 2 120 12 vR12_132

private theorem pR12_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 13 1 2 vR12_132 = vR12_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_120 : Nodes.pack (R.drop 120) 23500 13 1 2 0 = vR12_120 :=
  Nodes.suffix (start := 120) (count := 12) qR12_132 pR12_120

private noncomputable def vR12_108 : Nat :=
  fastBlock! R 23500 13 1 2 108 12 vR12_120

private theorem pR12_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 13 1 2 vR12_120 = vR12_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_108 : Nodes.pack (R.drop 108) 23500 13 1 2 0 = vR12_108 :=
  Nodes.suffix (start := 108) (count := 12) qR12_120 pR12_108

private noncomputable def vR12_96 : Nat :=
  fastBlock! R 23500 13 1 2 96 12 vR12_108

private theorem pR12_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 13 1 2 vR12_108 = vR12_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_96 : Nodes.pack (R.drop 96) 23500 13 1 2 0 = vR12_96 :=
  Nodes.suffix (start := 96) (count := 12) qR12_108 pR12_96

private noncomputable def vR12_84 : Nat :=
  fastBlock! R 23500 13 1 2 84 12 vR12_96

private theorem pR12_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 13 1 2 vR12_96 = vR12_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_84 : Nodes.pack (R.drop 84) 23500 13 1 2 0 = vR12_84 :=
  Nodes.suffix (start := 84) (count := 12) qR12_96 pR12_84

private noncomputable def vR12_72 : Nat :=
  fastBlock! R 23500 13 1 2 72 12 vR12_84

private theorem pR12_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 13 1 2 vR12_84 = vR12_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_72 : Nodes.pack (R.drop 72) 23500 13 1 2 0 = vR12_72 :=
  Nodes.suffix (start := 72) (count := 12) qR12_84 pR12_72

private noncomputable def vR12_60 : Nat :=
  fastBlock! R 23500 13 1 2 60 12 vR12_72

private theorem pR12_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 13 1 2 vR12_72 = vR12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_60 : Nodes.pack (R.drop 60) 23500 13 1 2 0 = vR12_60 :=
  Nodes.suffix (start := 60) (count := 12) qR12_72 pR12_60

private noncomputable def vR12_48 : Nat :=
  fastBlock! R 23500 13 1 2 48 12 vR12_60

private theorem pR12_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 13 1 2 vR12_60 = vR12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_48 : Nodes.pack (R.drop 48) 23500 13 1 2 0 = vR12_48 :=
  Nodes.suffix (start := 48) (count := 12) qR12_60 pR12_48

private noncomputable def vR12_36 : Nat :=
  fastBlock! R 23500 13 1 2 36 12 vR12_48

private theorem pR12_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 13 1 2 vR12_48 = vR12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_36 : Nodes.pack (R.drop 36) 23500 13 1 2 0 = vR12_36 :=
  Nodes.suffix (start := 36) (count := 12) qR12_48 pR12_36

private noncomputable def vR12_24 : Nat :=
  fastBlock! R 23500 13 1 2 24 12 vR12_36

private theorem pR12_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 13 1 2 vR12_36 = vR12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_24 : Nodes.pack (R.drop 24) 23500 13 1 2 0 = vR12_24 :=
  Nodes.suffix (start := 24) (count := 12) qR12_36 pR12_24

private noncomputable def vR12_12 : Nat :=
  fastBlock! R 23500 13 1 2 12 12 vR12_24

private theorem pR12_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 13 1 2 vR12_24 = vR12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_12 : Nodes.pack (R.drop 12) 23500 13 1 2 0 = vR12_12 :=
  Nodes.suffix (start := 12) (count := 12) qR12_24 pR12_12

private noncomputable def vR12_0 : Nat :=
  fastBlock! R 23500 13 1 2 0 12 vR12_12

private theorem pR12_0 :
    Nodes.pack (R.take 12) 23500 13 1 2 vR12_12 = vR12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_0 : Nodes.pack R 23500 13 1 2 0 = vR12_0 :=
  Nodes.first (count := 12) qR12_12 pR12_0

theorem verifyA12 : Nodes.widePack L 23500 13 1 2 0 = Nodes.widePack R 23500 13 1 2 0 := by
  exact (Nodes.widePack_eq L 23500 13 1 2 0).trans
    (qL12_0.trans ((show vL12_0 = vR12_0 from rfl).trans
      (qR12_0.symm.trans (Nodes.widePack_eq R 23500 13 1 2 0).symm)))

private noncomputable def vL13_228 : Nat :=
  fastBlock! L 23500 21 1 3 228 5 0

private theorem qL13_228 : Nodes.pack (L.drop 228) 23500 21 1 3 0 = vL13_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL13_216 : Nat :=
  fastBlock! L 23500 21 1 3 216 12 vL13_228

private theorem pL13_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 21 1 3 vL13_228 = vL13_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_216 : Nodes.pack (L.drop 216) 23500 21 1 3 0 = vL13_216 :=
  Nodes.suffix (start := 216) (count := 12) qL13_228 pL13_216

private noncomputable def vL13_204 : Nat :=
  fastBlock! L 23500 21 1 3 204 12 vL13_216

private theorem pL13_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 21 1 3 vL13_216 = vL13_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_204 : Nodes.pack (L.drop 204) 23500 21 1 3 0 = vL13_204 :=
  Nodes.suffix (start := 204) (count := 12) qL13_216 pL13_204

private noncomputable def vL13_192 : Nat :=
  fastBlock! L 23500 21 1 3 192 12 vL13_204

private theorem pL13_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 21 1 3 vL13_204 = vL13_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_192 : Nodes.pack (L.drop 192) 23500 21 1 3 0 = vL13_192 :=
  Nodes.suffix (start := 192) (count := 12) qL13_204 pL13_192

private noncomputable def vL13_180 : Nat :=
  fastBlock! L 23500 21 1 3 180 12 vL13_192

private theorem pL13_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 21 1 3 vL13_192 = vL13_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_180 : Nodes.pack (L.drop 180) 23500 21 1 3 0 = vL13_180 :=
  Nodes.suffix (start := 180) (count := 12) qL13_192 pL13_180

private noncomputable def vL13_168 : Nat :=
  fastBlock! L 23500 21 1 3 168 12 vL13_180

private theorem pL13_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 21 1 3 vL13_180 = vL13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_168 : Nodes.pack (L.drop 168) 23500 21 1 3 0 = vL13_168 :=
  Nodes.suffix (start := 168) (count := 12) qL13_180 pL13_168

private noncomputable def vL13_156 : Nat :=
  fastBlock! L 23500 21 1 3 156 12 vL13_168

private theorem pL13_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 21 1 3 vL13_168 = vL13_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_156 : Nodes.pack (L.drop 156) 23500 21 1 3 0 = vL13_156 :=
  Nodes.suffix (start := 156) (count := 12) qL13_168 pL13_156

private noncomputable def vL13_144 : Nat :=
  fastBlock! L 23500 21 1 3 144 12 vL13_156

private theorem pL13_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 21 1 3 vL13_156 = vL13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_144 : Nodes.pack (L.drop 144) 23500 21 1 3 0 = vL13_144 :=
  Nodes.suffix (start := 144) (count := 12) qL13_156 pL13_144

private noncomputable def vL13_132 : Nat :=
  fastBlock! L 23500 21 1 3 132 12 vL13_144

private theorem pL13_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 21 1 3 vL13_144 = vL13_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_132 : Nodes.pack (L.drop 132) 23500 21 1 3 0 = vL13_132 :=
  Nodes.suffix (start := 132) (count := 12) qL13_144 pL13_132

private noncomputable def vL13_120 : Nat :=
  fastBlock! L 23500 21 1 3 120 12 vL13_132

private theorem pL13_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 21 1 3 vL13_132 = vL13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_120 : Nodes.pack (L.drop 120) 23500 21 1 3 0 = vL13_120 :=
  Nodes.suffix (start := 120) (count := 12) qL13_132 pL13_120

private noncomputable def vL13_108 : Nat :=
  fastBlock! L 23500 21 1 3 108 12 vL13_120

private theorem pL13_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 21 1 3 vL13_120 = vL13_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_108 : Nodes.pack (L.drop 108) 23500 21 1 3 0 = vL13_108 :=
  Nodes.suffix (start := 108) (count := 12) qL13_120 pL13_108

private noncomputable def vL13_96 : Nat :=
  fastBlock! L 23500 21 1 3 96 12 vL13_108

private theorem pL13_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 21 1 3 vL13_108 = vL13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_96 : Nodes.pack (L.drop 96) 23500 21 1 3 0 = vL13_96 :=
  Nodes.suffix (start := 96) (count := 12) qL13_108 pL13_96

private noncomputable def vL13_84 : Nat :=
  fastBlock! L 23500 21 1 3 84 12 vL13_96

private theorem pL13_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 21 1 3 vL13_96 = vL13_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_84 : Nodes.pack (L.drop 84) 23500 21 1 3 0 = vL13_84 :=
  Nodes.suffix (start := 84) (count := 12) qL13_96 pL13_84

private noncomputable def vL13_72 : Nat :=
  fastBlock! L 23500 21 1 3 72 12 vL13_84

private theorem pL13_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 21 1 3 vL13_84 = vL13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_72 : Nodes.pack (L.drop 72) 23500 21 1 3 0 = vL13_72 :=
  Nodes.suffix (start := 72) (count := 12) qL13_84 pL13_72

private noncomputable def vL13_60 : Nat :=
  fastBlock! L 23500 21 1 3 60 12 vL13_72

private theorem pL13_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 21 1 3 vL13_72 = vL13_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_60 : Nodes.pack (L.drop 60) 23500 21 1 3 0 = vL13_60 :=
  Nodes.suffix (start := 60) (count := 12) qL13_72 pL13_60

private noncomputable def vL13_48 : Nat :=
  fastBlock! L 23500 21 1 3 48 12 vL13_60

private theorem pL13_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 21 1 3 vL13_60 = vL13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_48 : Nodes.pack (L.drop 48) 23500 21 1 3 0 = vL13_48 :=
  Nodes.suffix (start := 48) (count := 12) qL13_60 pL13_48

private noncomputable def vL13_36 : Nat :=
  fastBlock! L 23500 21 1 3 36 12 vL13_48

private theorem pL13_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 21 1 3 vL13_48 = vL13_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_36 : Nodes.pack (L.drop 36) 23500 21 1 3 0 = vL13_36 :=
  Nodes.suffix (start := 36) (count := 12) qL13_48 pL13_36

private noncomputable def vL13_24 : Nat :=
  fastBlock! L 23500 21 1 3 24 12 vL13_36

private theorem pL13_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 21 1 3 vL13_36 = vL13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_24 : Nodes.pack (L.drop 24) 23500 21 1 3 0 = vL13_24 :=
  Nodes.suffix (start := 24) (count := 12) qL13_36 pL13_24

private noncomputable def vL13_12 : Nat :=
  fastBlock! L 23500 21 1 3 12 12 vL13_24

private theorem pL13_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 21 1 3 vL13_24 = vL13_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_12 : Nodes.pack (L.drop 12) 23500 21 1 3 0 = vL13_12 :=
  Nodes.suffix (start := 12) (count := 12) qL13_24 pL13_12

private noncomputable def vL13_0 : Nat :=
  fastBlock! L 23500 21 1 3 0 12 vL13_12

private theorem pL13_0 :
    Nodes.pack (L.take 12) 23500 21 1 3 vL13_12 = vL13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL13_0 : Nodes.pack L 23500 21 1 3 0 = vL13_0 :=
  Nodes.first (count := 12) qL13_12 pL13_0

private noncomputable def vR13_228 : Nat :=
  fastBlock! R 23500 21 1 3 228 5 0

private theorem qR13_228 : Nodes.pack (R.drop 228) 23500 21 1 3 0 = vR13_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR13_216 : Nat :=
  fastBlock! R 23500 21 1 3 216 12 vR13_228

private theorem pR13_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 21 1 3 vR13_228 = vR13_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_216 : Nodes.pack (R.drop 216) 23500 21 1 3 0 = vR13_216 :=
  Nodes.suffix (start := 216) (count := 12) qR13_228 pR13_216

private noncomputable def vR13_204 : Nat :=
  fastBlock! R 23500 21 1 3 204 12 vR13_216

private theorem pR13_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 21 1 3 vR13_216 = vR13_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_204 : Nodes.pack (R.drop 204) 23500 21 1 3 0 = vR13_204 :=
  Nodes.suffix (start := 204) (count := 12) qR13_216 pR13_204

private noncomputable def vR13_192 : Nat :=
  fastBlock! R 23500 21 1 3 192 12 vR13_204

private theorem pR13_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 21 1 3 vR13_204 = vR13_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_192 : Nodes.pack (R.drop 192) 23500 21 1 3 0 = vR13_192 :=
  Nodes.suffix (start := 192) (count := 12) qR13_204 pR13_192

private noncomputable def vR13_180 : Nat :=
  fastBlock! R 23500 21 1 3 180 12 vR13_192

private theorem pR13_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 21 1 3 vR13_192 = vR13_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_180 : Nodes.pack (R.drop 180) 23500 21 1 3 0 = vR13_180 :=
  Nodes.suffix (start := 180) (count := 12) qR13_192 pR13_180

private noncomputable def vR13_168 : Nat :=
  fastBlock! R 23500 21 1 3 168 12 vR13_180

private theorem pR13_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 21 1 3 vR13_180 = vR13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_168 : Nodes.pack (R.drop 168) 23500 21 1 3 0 = vR13_168 :=
  Nodes.suffix (start := 168) (count := 12) qR13_180 pR13_168

private noncomputable def vR13_156 : Nat :=
  fastBlock! R 23500 21 1 3 156 12 vR13_168

private theorem pR13_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 21 1 3 vR13_168 = vR13_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_156 : Nodes.pack (R.drop 156) 23500 21 1 3 0 = vR13_156 :=
  Nodes.suffix (start := 156) (count := 12) qR13_168 pR13_156

private noncomputable def vR13_144 : Nat :=
  fastBlock! R 23500 21 1 3 144 12 vR13_156

private theorem pR13_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 21 1 3 vR13_156 = vR13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_144 : Nodes.pack (R.drop 144) 23500 21 1 3 0 = vR13_144 :=
  Nodes.suffix (start := 144) (count := 12) qR13_156 pR13_144

private noncomputable def vR13_132 : Nat :=
  fastBlock! R 23500 21 1 3 132 12 vR13_144

private theorem pR13_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 21 1 3 vR13_144 = vR13_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_132 : Nodes.pack (R.drop 132) 23500 21 1 3 0 = vR13_132 :=
  Nodes.suffix (start := 132) (count := 12) qR13_144 pR13_132

private noncomputable def vR13_120 : Nat :=
  fastBlock! R 23500 21 1 3 120 12 vR13_132

private theorem pR13_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 21 1 3 vR13_132 = vR13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_120 : Nodes.pack (R.drop 120) 23500 21 1 3 0 = vR13_120 :=
  Nodes.suffix (start := 120) (count := 12) qR13_132 pR13_120

private noncomputable def vR13_108 : Nat :=
  fastBlock! R 23500 21 1 3 108 12 vR13_120

private theorem pR13_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 21 1 3 vR13_120 = vR13_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_108 : Nodes.pack (R.drop 108) 23500 21 1 3 0 = vR13_108 :=
  Nodes.suffix (start := 108) (count := 12) qR13_120 pR13_108

private noncomputable def vR13_96 : Nat :=
  fastBlock! R 23500 21 1 3 96 12 vR13_108

private theorem pR13_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 21 1 3 vR13_108 = vR13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_96 : Nodes.pack (R.drop 96) 23500 21 1 3 0 = vR13_96 :=
  Nodes.suffix (start := 96) (count := 12) qR13_108 pR13_96

private noncomputable def vR13_84 : Nat :=
  fastBlock! R 23500 21 1 3 84 12 vR13_96

private theorem pR13_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 21 1 3 vR13_96 = vR13_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_84 : Nodes.pack (R.drop 84) 23500 21 1 3 0 = vR13_84 :=
  Nodes.suffix (start := 84) (count := 12) qR13_96 pR13_84

private noncomputable def vR13_72 : Nat :=
  fastBlock! R 23500 21 1 3 72 12 vR13_84

private theorem pR13_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 21 1 3 vR13_84 = vR13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_72 : Nodes.pack (R.drop 72) 23500 21 1 3 0 = vR13_72 :=
  Nodes.suffix (start := 72) (count := 12) qR13_84 pR13_72

private noncomputable def vR13_60 : Nat :=
  fastBlock! R 23500 21 1 3 60 12 vR13_72

private theorem pR13_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 21 1 3 vR13_72 = vR13_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_60 : Nodes.pack (R.drop 60) 23500 21 1 3 0 = vR13_60 :=
  Nodes.suffix (start := 60) (count := 12) qR13_72 pR13_60

private noncomputable def vR13_48 : Nat :=
  fastBlock! R 23500 21 1 3 48 12 vR13_60

private theorem pR13_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 21 1 3 vR13_60 = vR13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_48 : Nodes.pack (R.drop 48) 23500 21 1 3 0 = vR13_48 :=
  Nodes.suffix (start := 48) (count := 12) qR13_60 pR13_48

private noncomputable def vR13_36 : Nat :=
  fastBlock! R 23500 21 1 3 36 12 vR13_48

private theorem pR13_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 21 1 3 vR13_48 = vR13_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_36 : Nodes.pack (R.drop 36) 23500 21 1 3 0 = vR13_36 :=
  Nodes.suffix (start := 36) (count := 12) qR13_48 pR13_36

private noncomputable def vR13_24 : Nat :=
  fastBlock! R 23500 21 1 3 24 12 vR13_36

private theorem pR13_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 21 1 3 vR13_36 = vR13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_24 : Nodes.pack (R.drop 24) 23500 21 1 3 0 = vR13_24 :=
  Nodes.suffix (start := 24) (count := 12) qR13_36 pR13_24

private noncomputable def vR13_12 : Nat :=
  fastBlock! R 23500 21 1 3 12 12 vR13_24

private theorem pR13_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 21 1 3 vR13_24 = vR13_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_12 : Nodes.pack (R.drop 12) 23500 21 1 3 0 = vR13_12 :=
  Nodes.suffix (start := 12) (count := 12) qR13_24 pR13_12

private noncomputable def vR13_0 : Nat :=
  fastBlock! R 23500 21 1 3 0 12 vR13_12

private theorem pR13_0 :
    Nodes.pack (R.take 12) 23500 21 1 3 vR13_12 = vR13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR13_0 : Nodes.pack R 23500 21 1 3 0 = vR13_0 :=
  Nodes.first (count := 12) qR13_12 pR13_0

theorem verifyA13 : Nodes.widePack L 23500 21 1 3 0 = Nodes.widePack R 23500 21 1 3 0 := by
  exact (Nodes.widePack_eq L 23500 21 1 3 0).trans
    (qL13_0.trans ((show vL13_0 = vR13_0 from rfl).trans
      (qR13_0.symm.trans (Nodes.widePack_eq R 23500 21 1 3 0).symm)))

private noncomputable def vL15_232 : Nat :=
  fastBlock! L 23500 26 1 5 232 1 0

private theorem qL15_232 : Nodes.pack (L.drop 232) 23500 26 1 5 0 = vL15_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL15_224 : Nat :=
  fastBlock! L 23500 26 1 5 224 8 vL15_232

private theorem pL15_224 :
    Nodes.pack ((L.drop 224).take 8) 23500 26 1 5 vL15_232 = vL15_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_224 : Nodes.pack (L.drop 224) 23500 26 1 5 0 = vL15_224 :=
  Nodes.suffix (start := 224) (count := 8) qL15_232 pL15_224

private noncomputable def vL15_216 : Nat :=
  fastBlock! L 23500 26 1 5 216 8 vL15_224

private theorem pL15_216 :
    Nodes.pack ((L.drop 216).take 8) 23500 26 1 5 vL15_224 = vL15_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_216 : Nodes.pack (L.drop 216) 23500 26 1 5 0 = vL15_216 :=
  Nodes.suffix (start := 216) (count := 8) qL15_224 pL15_216

private noncomputable def vL15_208 : Nat :=
  fastBlock! L 23500 26 1 5 208 8 vL15_216

private theorem pL15_208 :
    Nodes.pack ((L.drop 208).take 8) 23500 26 1 5 vL15_216 = vL15_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_208 : Nodes.pack (L.drop 208) 23500 26 1 5 0 = vL15_208 :=
  Nodes.suffix (start := 208) (count := 8) qL15_216 pL15_208

private noncomputable def vL15_200 : Nat :=
  fastBlock! L 23500 26 1 5 200 8 vL15_208

private theorem pL15_200 :
    Nodes.pack ((L.drop 200).take 8) 23500 26 1 5 vL15_208 = vL15_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_200 : Nodes.pack (L.drop 200) 23500 26 1 5 0 = vL15_200 :=
  Nodes.suffix (start := 200) (count := 8) qL15_208 pL15_200

private noncomputable def vL15_192 : Nat :=
  fastBlock! L 23500 26 1 5 192 8 vL15_200

private theorem pL15_192 :
    Nodes.pack ((L.drop 192).take 8) 23500 26 1 5 vL15_200 = vL15_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_192 : Nodes.pack (L.drop 192) 23500 26 1 5 0 = vL15_192 :=
  Nodes.suffix (start := 192) (count := 8) qL15_200 pL15_192

private noncomputable def vL15_184 : Nat :=
  fastBlock! L 23500 26 1 5 184 8 vL15_192

private theorem pL15_184 :
    Nodes.pack ((L.drop 184).take 8) 23500 26 1 5 vL15_192 = vL15_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_184 : Nodes.pack (L.drop 184) 23500 26 1 5 0 = vL15_184 :=
  Nodes.suffix (start := 184) (count := 8) qL15_192 pL15_184

private noncomputable def vL15_176 : Nat :=
  fastBlock! L 23500 26 1 5 176 8 vL15_184

private theorem pL15_176 :
    Nodes.pack ((L.drop 176).take 8) 23500 26 1 5 vL15_184 = vL15_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_176 : Nodes.pack (L.drop 176) 23500 26 1 5 0 = vL15_176 :=
  Nodes.suffix (start := 176) (count := 8) qL15_184 pL15_176

private noncomputable def vL15_168 : Nat :=
  fastBlock! L 23500 26 1 5 168 8 vL15_176

private theorem pL15_168 :
    Nodes.pack ((L.drop 168).take 8) 23500 26 1 5 vL15_176 = vL15_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_168 : Nodes.pack (L.drop 168) 23500 26 1 5 0 = vL15_168 :=
  Nodes.suffix (start := 168) (count := 8) qL15_176 pL15_168

private noncomputable def vL15_160 : Nat :=
  fastBlock! L 23500 26 1 5 160 8 vL15_168

private theorem pL15_160 :
    Nodes.pack ((L.drop 160).take 8) 23500 26 1 5 vL15_168 = vL15_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_160 : Nodes.pack (L.drop 160) 23500 26 1 5 0 = vL15_160 :=
  Nodes.suffix (start := 160) (count := 8) qL15_168 pL15_160

private noncomputable def vL15_152 : Nat :=
  fastBlock! L 23500 26 1 5 152 8 vL15_160

private theorem pL15_152 :
    Nodes.pack ((L.drop 152).take 8) 23500 26 1 5 vL15_160 = vL15_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_152 : Nodes.pack (L.drop 152) 23500 26 1 5 0 = vL15_152 :=
  Nodes.suffix (start := 152) (count := 8) qL15_160 pL15_152

private noncomputable def vL15_144 : Nat :=
  fastBlock! L 23500 26 1 5 144 8 vL15_152

private theorem pL15_144 :
    Nodes.pack ((L.drop 144).take 8) 23500 26 1 5 vL15_152 = vL15_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_144 : Nodes.pack (L.drop 144) 23500 26 1 5 0 = vL15_144 :=
  Nodes.suffix (start := 144) (count := 8) qL15_152 pL15_144

private noncomputable def vL15_136 : Nat :=
  fastBlock! L 23500 26 1 5 136 8 vL15_144

private theorem pL15_136 :
    Nodes.pack ((L.drop 136).take 8) 23500 26 1 5 vL15_144 = vL15_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_136 : Nodes.pack (L.drop 136) 23500 26 1 5 0 = vL15_136 :=
  Nodes.suffix (start := 136) (count := 8) qL15_144 pL15_136

private noncomputable def vL15_128 : Nat :=
  fastBlock! L 23500 26 1 5 128 8 vL15_136

private theorem pL15_128 :
    Nodes.pack ((L.drop 128).take 8) 23500 26 1 5 vL15_136 = vL15_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_128 : Nodes.pack (L.drop 128) 23500 26 1 5 0 = vL15_128 :=
  Nodes.suffix (start := 128) (count := 8) qL15_136 pL15_128

private noncomputable def vL15_120 : Nat :=
  fastBlock! L 23500 26 1 5 120 8 vL15_128

private theorem pL15_120 :
    Nodes.pack ((L.drop 120).take 8) 23500 26 1 5 vL15_128 = vL15_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_120 : Nodes.pack (L.drop 120) 23500 26 1 5 0 = vL15_120 :=
  Nodes.suffix (start := 120) (count := 8) qL15_128 pL15_120

private noncomputable def vL15_112 : Nat :=
  fastBlock! L 23500 26 1 5 112 8 vL15_120

private theorem pL15_112 :
    Nodes.pack ((L.drop 112).take 8) 23500 26 1 5 vL15_120 = vL15_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_112 : Nodes.pack (L.drop 112) 23500 26 1 5 0 = vL15_112 :=
  Nodes.suffix (start := 112) (count := 8) qL15_120 pL15_112

private noncomputable def vL15_104 : Nat :=
  fastBlock! L 23500 26 1 5 104 8 vL15_112

private theorem pL15_104 :
    Nodes.pack ((L.drop 104).take 8) 23500 26 1 5 vL15_112 = vL15_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_104 : Nodes.pack (L.drop 104) 23500 26 1 5 0 = vL15_104 :=
  Nodes.suffix (start := 104) (count := 8) qL15_112 pL15_104

private noncomputable def vL15_96 : Nat :=
  fastBlock! L 23500 26 1 5 96 8 vL15_104

private theorem pL15_96 :
    Nodes.pack ((L.drop 96).take 8) 23500 26 1 5 vL15_104 = vL15_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_96 : Nodes.pack (L.drop 96) 23500 26 1 5 0 = vL15_96 :=
  Nodes.suffix (start := 96) (count := 8) qL15_104 pL15_96

private noncomputable def vL15_88 : Nat :=
  fastBlock! L 23500 26 1 5 88 8 vL15_96

private theorem pL15_88 :
    Nodes.pack ((L.drop 88).take 8) 23500 26 1 5 vL15_96 = vL15_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_88 : Nodes.pack (L.drop 88) 23500 26 1 5 0 = vL15_88 :=
  Nodes.suffix (start := 88) (count := 8) qL15_96 pL15_88

private noncomputable def vL15_80 : Nat :=
  fastBlock! L 23500 26 1 5 80 8 vL15_88

private theorem pL15_80 :
    Nodes.pack ((L.drop 80).take 8) 23500 26 1 5 vL15_88 = vL15_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_80 : Nodes.pack (L.drop 80) 23500 26 1 5 0 = vL15_80 :=
  Nodes.suffix (start := 80) (count := 8) qL15_88 pL15_80

private noncomputable def vL15_72 : Nat :=
  fastBlock! L 23500 26 1 5 72 8 vL15_80

private theorem pL15_72 :
    Nodes.pack ((L.drop 72).take 8) 23500 26 1 5 vL15_80 = vL15_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_72 : Nodes.pack (L.drop 72) 23500 26 1 5 0 = vL15_72 :=
  Nodes.suffix (start := 72) (count := 8) qL15_80 pL15_72

private noncomputable def vL15_64 : Nat :=
  fastBlock! L 23500 26 1 5 64 8 vL15_72

private theorem pL15_64 :
    Nodes.pack ((L.drop 64).take 8) 23500 26 1 5 vL15_72 = vL15_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_64 : Nodes.pack (L.drop 64) 23500 26 1 5 0 = vL15_64 :=
  Nodes.suffix (start := 64) (count := 8) qL15_72 pL15_64

private noncomputable def vL15_56 : Nat :=
  fastBlock! L 23500 26 1 5 56 8 vL15_64

private theorem pL15_56 :
    Nodes.pack ((L.drop 56).take 8) 23500 26 1 5 vL15_64 = vL15_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_56 : Nodes.pack (L.drop 56) 23500 26 1 5 0 = vL15_56 :=
  Nodes.suffix (start := 56) (count := 8) qL15_64 pL15_56

private noncomputable def vL15_48 : Nat :=
  fastBlock! L 23500 26 1 5 48 8 vL15_56

private theorem pL15_48 :
    Nodes.pack ((L.drop 48).take 8) 23500 26 1 5 vL15_56 = vL15_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_48 : Nodes.pack (L.drop 48) 23500 26 1 5 0 = vL15_48 :=
  Nodes.suffix (start := 48) (count := 8) qL15_56 pL15_48

private noncomputable def vL15_40 : Nat :=
  fastBlock! L 23500 26 1 5 40 8 vL15_48

private theorem pL15_40 :
    Nodes.pack ((L.drop 40).take 8) 23500 26 1 5 vL15_48 = vL15_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_40 : Nodes.pack (L.drop 40) 23500 26 1 5 0 = vL15_40 :=
  Nodes.suffix (start := 40) (count := 8) qL15_48 pL15_40

private noncomputable def vL15_32 : Nat :=
  fastBlock! L 23500 26 1 5 32 8 vL15_40

private theorem pL15_32 :
    Nodes.pack ((L.drop 32).take 8) 23500 26 1 5 vL15_40 = vL15_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_32 : Nodes.pack (L.drop 32) 23500 26 1 5 0 = vL15_32 :=
  Nodes.suffix (start := 32) (count := 8) qL15_40 pL15_32

private noncomputable def vL15_24 : Nat :=
  fastBlock! L 23500 26 1 5 24 8 vL15_32

private theorem pL15_24 :
    Nodes.pack ((L.drop 24).take 8) 23500 26 1 5 vL15_32 = vL15_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_24 : Nodes.pack (L.drop 24) 23500 26 1 5 0 = vL15_24 :=
  Nodes.suffix (start := 24) (count := 8) qL15_32 pL15_24

private noncomputable def vL15_16 : Nat :=
  fastBlock! L 23500 26 1 5 16 8 vL15_24

private theorem pL15_16 :
    Nodes.pack ((L.drop 16).take 8) 23500 26 1 5 vL15_24 = vL15_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_16 : Nodes.pack (L.drop 16) 23500 26 1 5 0 = vL15_16 :=
  Nodes.suffix (start := 16) (count := 8) qL15_24 pL15_16

private noncomputable def vL15_8 : Nat :=
  fastBlock! L 23500 26 1 5 8 8 vL15_16

private theorem pL15_8 :
    Nodes.pack ((L.drop 8).take 8) 23500 26 1 5 vL15_16 = vL15_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_8 : Nodes.pack (L.drop 8) 23500 26 1 5 0 = vL15_8 :=
  Nodes.suffix (start := 8) (count := 8) qL15_16 pL15_8

private noncomputable def vL15_0 : Nat :=
  fastBlock! L 23500 26 1 5 0 8 vL15_8

private theorem pL15_0 :
    Nodes.pack (L.take 8) 23500 26 1 5 vL15_8 = vL15_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL15_0 : Nodes.pack L 23500 26 1 5 0 = vL15_0 :=
  Nodes.first (count := 8) qL15_8 pL15_0

private noncomputable def vR15_232 : Nat :=
  fastBlock! R 23500 26 1 5 232 1 0

private theorem qR15_232 : Nodes.pack (R.drop 232) 23500 26 1 5 0 = vR15_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR15_224 : Nat :=
  fastBlock! R 23500 26 1 5 224 8 vR15_232

private theorem pR15_224 :
    Nodes.pack ((R.drop 224).take 8) 23500 26 1 5 vR15_232 = vR15_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_224 : Nodes.pack (R.drop 224) 23500 26 1 5 0 = vR15_224 :=
  Nodes.suffix (start := 224) (count := 8) qR15_232 pR15_224

private noncomputable def vR15_216 : Nat :=
  fastBlock! R 23500 26 1 5 216 8 vR15_224

private theorem pR15_216 :
    Nodes.pack ((R.drop 216).take 8) 23500 26 1 5 vR15_224 = vR15_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_216 : Nodes.pack (R.drop 216) 23500 26 1 5 0 = vR15_216 :=
  Nodes.suffix (start := 216) (count := 8) qR15_224 pR15_216

private noncomputable def vR15_208 : Nat :=
  fastBlock! R 23500 26 1 5 208 8 vR15_216

private theorem pR15_208 :
    Nodes.pack ((R.drop 208).take 8) 23500 26 1 5 vR15_216 = vR15_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_208 : Nodes.pack (R.drop 208) 23500 26 1 5 0 = vR15_208 :=
  Nodes.suffix (start := 208) (count := 8) qR15_216 pR15_208

private noncomputable def vR15_200 : Nat :=
  fastBlock! R 23500 26 1 5 200 8 vR15_208

private theorem pR15_200 :
    Nodes.pack ((R.drop 200).take 8) 23500 26 1 5 vR15_208 = vR15_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_200 : Nodes.pack (R.drop 200) 23500 26 1 5 0 = vR15_200 :=
  Nodes.suffix (start := 200) (count := 8) qR15_208 pR15_200

private noncomputable def vR15_192 : Nat :=
  fastBlock! R 23500 26 1 5 192 8 vR15_200

private theorem pR15_192 :
    Nodes.pack ((R.drop 192).take 8) 23500 26 1 5 vR15_200 = vR15_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_192 : Nodes.pack (R.drop 192) 23500 26 1 5 0 = vR15_192 :=
  Nodes.suffix (start := 192) (count := 8) qR15_200 pR15_192

private noncomputable def vR15_184 : Nat :=
  fastBlock! R 23500 26 1 5 184 8 vR15_192

private theorem pR15_184 :
    Nodes.pack ((R.drop 184).take 8) 23500 26 1 5 vR15_192 = vR15_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_184 : Nodes.pack (R.drop 184) 23500 26 1 5 0 = vR15_184 :=
  Nodes.suffix (start := 184) (count := 8) qR15_192 pR15_184

private noncomputable def vR15_176 : Nat :=
  fastBlock! R 23500 26 1 5 176 8 vR15_184

private theorem pR15_176 :
    Nodes.pack ((R.drop 176).take 8) 23500 26 1 5 vR15_184 = vR15_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_176 : Nodes.pack (R.drop 176) 23500 26 1 5 0 = vR15_176 :=
  Nodes.suffix (start := 176) (count := 8) qR15_184 pR15_176

private noncomputable def vR15_168 : Nat :=
  fastBlock! R 23500 26 1 5 168 8 vR15_176

private theorem pR15_168 :
    Nodes.pack ((R.drop 168).take 8) 23500 26 1 5 vR15_176 = vR15_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_168 : Nodes.pack (R.drop 168) 23500 26 1 5 0 = vR15_168 :=
  Nodes.suffix (start := 168) (count := 8) qR15_176 pR15_168

private noncomputable def vR15_160 : Nat :=
  fastBlock! R 23500 26 1 5 160 8 vR15_168

private theorem pR15_160 :
    Nodes.pack ((R.drop 160).take 8) 23500 26 1 5 vR15_168 = vR15_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_160 : Nodes.pack (R.drop 160) 23500 26 1 5 0 = vR15_160 :=
  Nodes.suffix (start := 160) (count := 8) qR15_168 pR15_160

private noncomputable def vR15_152 : Nat :=
  fastBlock! R 23500 26 1 5 152 8 vR15_160

private theorem pR15_152 :
    Nodes.pack ((R.drop 152).take 8) 23500 26 1 5 vR15_160 = vR15_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_152 : Nodes.pack (R.drop 152) 23500 26 1 5 0 = vR15_152 :=
  Nodes.suffix (start := 152) (count := 8) qR15_160 pR15_152

private noncomputable def vR15_144 : Nat :=
  fastBlock! R 23500 26 1 5 144 8 vR15_152

private theorem pR15_144 :
    Nodes.pack ((R.drop 144).take 8) 23500 26 1 5 vR15_152 = vR15_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_144 : Nodes.pack (R.drop 144) 23500 26 1 5 0 = vR15_144 :=
  Nodes.suffix (start := 144) (count := 8) qR15_152 pR15_144

private noncomputable def vR15_136 : Nat :=
  fastBlock! R 23500 26 1 5 136 8 vR15_144

private theorem pR15_136 :
    Nodes.pack ((R.drop 136).take 8) 23500 26 1 5 vR15_144 = vR15_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_136 : Nodes.pack (R.drop 136) 23500 26 1 5 0 = vR15_136 :=
  Nodes.suffix (start := 136) (count := 8) qR15_144 pR15_136

private noncomputable def vR15_128 : Nat :=
  fastBlock! R 23500 26 1 5 128 8 vR15_136

private theorem pR15_128 :
    Nodes.pack ((R.drop 128).take 8) 23500 26 1 5 vR15_136 = vR15_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_128 : Nodes.pack (R.drop 128) 23500 26 1 5 0 = vR15_128 :=
  Nodes.suffix (start := 128) (count := 8) qR15_136 pR15_128

private noncomputable def vR15_120 : Nat :=
  fastBlock! R 23500 26 1 5 120 8 vR15_128

private theorem pR15_120 :
    Nodes.pack ((R.drop 120).take 8) 23500 26 1 5 vR15_128 = vR15_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_120 : Nodes.pack (R.drop 120) 23500 26 1 5 0 = vR15_120 :=
  Nodes.suffix (start := 120) (count := 8) qR15_128 pR15_120

private noncomputable def vR15_112 : Nat :=
  fastBlock! R 23500 26 1 5 112 8 vR15_120

private theorem pR15_112 :
    Nodes.pack ((R.drop 112).take 8) 23500 26 1 5 vR15_120 = vR15_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_112 : Nodes.pack (R.drop 112) 23500 26 1 5 0 = vR15_112 :=
  Nodes.suffix (start := 112) (count := 8) qR15_120 pR15_112

private noncomputable def vR15_104 : Nat :=
  fastBlock! R 23500 26 1 5 104 8 vR15_112

private theorem pR15_104 :
    Nodes.pack ((R.drop 104).take 8) 23500 26 1 5 vR15_112 = vR15_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_104 : Nodes.pack (R.drop 104) 23500 26 1 5 0 = vR15_104 :=
  Nodes.suffix (start := 104) (count := 8) qR15_112 pR15_104

private noncomputable def vR15_96 : Nat :=
  fastBlock! R 23500 26 1 5 96 8 vR15_104

private theorem pR15_96 :
    Nodes.pack ((R.drop 96).take 8) 23500 26 1 5 vR15_104 = vR15_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_96 : Nodes.pack (R.drop 96) 23500 26 1 5 0 = vR15_96 :=
  Nodes.suffix (start := 96) (count := 8) qR15_104 pR15_96

private noncomputable def vR15_88 : Nat :=
  fastBlock! R 23500 26 1 5 88 8 vR15_96

private theorem pR15_88 :
    Nodes.pack ((R.drop 88).take 8) 23500 26 1 5 vR15_96 = vR15_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_88 : Nodes.pack (R.drop 88) 23500 26 1 5 0 = vR15_88 :=
  Nodes.suffix (start := 88) (count := 8) qR15_96 pR15_88

private noncomputable def vR15_80 : Nat :=
  fastBlock! R 23500 26 1 5 80 8 vR15_88

private theorem pR15_80 :
    Nodes.pack ((R.drop 80).take 8) 23500 26 1 5 vR15_88 = vR15_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_80 : Nodes.pack (R.drop 80) 23500 26 1 5 0 = vR15_80 :=
  Nodes.suffix (start := 80) (count := 8) qR15_88 pR15_80

private noncomputable def vR15_72 : Nat :=
  fastBlock! R 23500 26 1 5 72 8 vR15_80

private theorem pR15_72 :
    Nodes.pack ((R.drop 72).take 8) 23500 26 1 5 vR15_80 = vR15_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_72 : Nodes.pack (R.drop 72) 23500 26 1 5 0 = vR15_72 :=
  Nodes.suffix (start := 72) (count := 8) qR15_80 pR15_72

private noncomputable def vR15_64 : Nat :=
  fastBlock! R 23500 26 1 5 64 8 vR15_72

private theorem pR15_64 :
    Nodes.pack ((R.drop 64).take 8) 23500 26 1 5 vR15_72 = vR15_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_64 : Nodes.pack (R.drop 64) 23500 26 1 5 0 = vR15_64 :=
  Nodes.suffix (start := 64) (count := 8) qR15_72 pR15_64

private noncomputable def vR15_56 : Nat :=
  fastBlock! R 23500 26 1 5 56 8 vR15_64

private theorem pR15_56 :
    Nodes.pack ((R.drop 56).take 8) 23500 26 1 5 vR15_64 = vR15_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_56 : Nodes.pack (R.drop 56) 23500 26 1 5 0 = vR15_56 :=
  Nodes.suffix (start := 56) (count := 8) qR15_64 pR15_56

private noncomputable def vR15_48 : Nat :=
  fastBlock! R 23500 26 1 5 48 8 vR15_56

private theorem pR15_48 :
    Nodes.pack ((R.drop 48).take 8) 23500 26 1 5 vR15_56 = vR15_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_48 : Nodes.pack (R.drop 48) 23500 26 1 5 0 = vR15_48 :=
  Nodes.suffix (start := 48) (count := 8) qR15_56 pR15_48

private noncomputable def vR15_40 : Nat :=
  fastBlock! R 23500 26 1 5 40 8 vR15_48

private theorem pR15_40 :
    Nodes.pack ((R.drop 40).take 8) 23500 26 1 5 vR15_48 = vR15_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_40 : Nodes.pack (R.drop 40) 23500 26 1 5 0 = vR15_40 :=
  Nodes.suffix (start := 40) (count := 8) qR15_48 pR15_40

private noncomputable def vR15_32 : Nat :=
  fastBlock! R 23500 26 1 5 32 8 vR15_40

private theorem pR15_32 :
    Nodes.pack ((R.drop 32).take 8) 23500 26 1 5 vR15_40 = vR15_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_32 : Nodes.pack (R.drop 32) 23500 26 1 5 0 = vR15_32 :=
  Nodes.suffix (start := 32) (count := 8) qR15_40 pR15_32

private noncomputable def vR15_24 : Nat :=
  fastBlock! R 23500 26 1 5 24 8 vR15_32

private theorem pR15_24 :
    Nodes.pack ((R.drop 24).take 8) 23500 26 1 5 vR15_32 = vR15_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_24 : Nodes.pack (R.drop 24) 23500 26 1 5 0 = vR15_24 :=
  Nodes.suffix (start := 24) (count := 8) qR15_32 pR15_24

private noncomputable def vR15_16 : Nat :=
  fastBlock! R 23500 26 1 5 16 8 vR15_24

private theorem pR15_16 :
    Nodes.pack ((R.drop 16).take 8) 23500 26 1 5 vR15_24 = vR15_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_16 : Nodes.pack (R.drop 16) 23500 26 1 5 0 = vR15_16 :=
  Nodes.suffix (start := 16) (count := 8) qR15_24 pR15_16

private noncomputable def vR15_8 : Nat :=
  fastBlock! R 23500 26 1 5 8 8 vR15_16

private theorem pR15_8 :
    Nodes.pack ((R.drop 8).take 8) 23500 26 1 5 vR15_16 = vR15_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_8 : Nodes.pack (R.drop 8) 23500 26 1 5 0 = vR15_8 :=
  Nodes.suffix (start := 8) (count := 8) qR15_16 pR15_8

private noncomputable def vR15_0 : Nat :=
  fastBlock! R 23500 26 1 5 0 8 vR15_8

private theorem pR15_0 :
    Nodes.pack (R.take 8) 23500 26 1 5 vR15_8 = vR15_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR15_0 : Nodes.pack R 23500 26 1 5 0 = vR15_0 :=
  Nodes.first (count := 8) qR15_8 pR15_0

theorem verifyA15 : Nodes.widePack L 23500 26 1 5 0 = Nodes.widePack R 23500 26 1 5 0 := by
  exact (Nodes.widePack_eq L 23500 26 1 5 0).trans
    (qL15_0.trans ((show vL15_0 = vR15_0 from rfl).trans
      (qR15_0.symm.trans (Nodes.widePack_eq R 23500 26 1 5 0).symm)))

private noncomputable def vL16_228 : Nat :=
  fastBlock! L 23500 18 1 6 228 5 0

private theorem qL16_228 : Nodes.pack (L.drop 228) 23500 18 1 6 0 = vL16_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL16_216 : Nat :=
  fastBlock! L 23500 18 1 6 216 12 vL16_228

private theorem pL16_216 :
    Nodes.pack ((L.drop 216).take 12) 23500 18 1 6 vL16_228 = vL16_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_216 : Nodes.pack (L.drop 216) 23500 18 1 6 0 = vL16_216 :=
  Nodes.suffix (start := 216) (count := 12) qL16_228 pL16_216

private noncomputable def vL16_204 : Nat :=
  fastBlock! L 23500 18 1 6 204 12 vL16_216

private theorem pL16_204 :
    Nodes.pack ((L.drop 204).take 12) 23500 18 1 6 vL16_216 = vL16_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_204 : Nodes.pack (L.drop 204) 23500 18 1 6 0 = vL16_204 :=
  Nodes.suffix (start := 204) (count := 12) qL16_216 pL16_204

private noncomputable def vL16_192 : Nat :=
  fastBlock! L 23500 18 1 6 192 12 vL16_204

private theorem pL16_192 :
    Nodes.pack ((L.drop 192).take 12) 23500 18 1 6 vL16_204 = vL16_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_192 : Nodes.pack (L.drop 192) 23500 18 1 6 0 = vL16_192 :=
  Nodes.suffix (start := 192) (count := 12) qL16_204 pL16_192

private noncomputable def vL16_180 : Nat :=
  fastBlock! L 23500 18 1 6 180 12 vL16_192

private theorem pL16_180 :
    Nodes.pack ((L.drop 180).take 12) 23500 18 1 6 vL16_192 = vL16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_180 : Nodes.pack (L.drop 180) 23500 18 1 6 0 = vL16_180 :=
  Nodes.suffix (start := 180) (count := 12) qL16_192 pL16_180

private noncomputable def vL16_168 : Nat :=
  fastBlock! L 23500 18 1 6 168 12 vL16_180

private theorem pL16_168 :
    Nodes.pack ((L.drop 168).take 12) 23500 18 1 6 vL16_180 = vL16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_168 : Nodes.pack (L.drop 168) 23500 18 1 6 0 = vL16_168 :=
  Nodes.suffix (start := 168) (count := 12) qL16_180 pL16_168

private noncomputable def vL16_156 : Nat :=
  fastBlock! L 23500 18 1 6 156 12 vL16_168

private theorem pL16_156 :
    Nodes.pack ((L.drop 156).take 12) 23500 18 1 6 vL16_168 = vL16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_156 : Nodes.pack (L.drop 156) 23500 18 1 6 0 = vL16_156 :=
  Nodes.suffix (start := 156) (count := 12) qL16_168 pL16_156

private noncomputable def vL16_144 : Nat :=
  fastBlock! L 23500 18 1 6 144 12 vL16_156

private theorem pL16_144 :
    Nodes.pack ((L.drop 144).take 12) 23500 18 1 6 vL16_156 = vL16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_144 : Nodes.pack (L.drop 144) 23500 18 1 6 0 = vL16_144 :=
  Nodes.suffix (start := 144) (count := 12) qL16_156 pL16_144

private noncomputable def vL16_132 : Nat :=
  fastBlock! L 23500 18 1 6 132 12 vL16_144

private theorem pL16_132 :
    Nodes.pack ((L.drop 132).take 12) 23500 18 1 6 vL16_144 = vL16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_132 : Nodes.pack (L.drop 132) 23500 18 1 6 0 = vL16_132 :=
  Nodes.suffix (start := 132) (count := 12) qL16_144 pL16_132

private noncomputable def vL16_120 : Nat :=
  fastBlock! L 23500 18 1 6 120 12 vL16_132

private theorem pL16_120 :
    Nodes.pack ((L.drop 120).take 12) 23500 18 1 6 vL16_132 = vL16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_120 : Nodes.pack (L.drop 120) 23500 18 1 6 0 = vL16_120 :=
  Nodes.suffix (start := 120) (count := 12) qL16_132 pL16_120

private noncomputable def vL16_108 : Nat :=
  fastBlock! L 23500 18 1 6 108 12 vL16_120

private theorem pL16_108 :
    Nodes.pack ((L.drop 108).take 12) 23500 18 1 6 vL16_120 = vL16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_108 : Nodes.pack (L.drop 108) 23500 18 1 6 0 = vL16_108 :=
  Nodes.suffix (start := 108) (count := 12) qL16_120 pL16_108

private noncomputable def vL16_96 : Nat :=
  fastBlock! L 23500 18 1 6 96 12 vL16_108

private theorem pL16_96 :
    Nodes.pack ((L.drop 96).take 12) 23500 18 1 6 vL16_108 = vL16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_96 : Nodes.pack (L.drop 96) 23500 18 1 6 0 = vL16_96 :=
  Nodes.suffix (start := 96) (count := 12) qL16_108 pL16_96

private noncomputable def vL16_84 : Nat :=
  fastBlock! L 23500 18 1 6 84 12 vL16_96

private theorem pL16_84 :
    Nodes.pack ((L.drop 84).take 12) 23500 18 1 6 vL16_96 = vL16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_84 : Nodes.pack (L.drop 84) 23500 18 1 6 0 = vL16_84 :=
  Nodes.suffix (start := 84) (count := 12) qL16_96 pL16_84

private noncomputable def vL16_72 : Nat :=
  fastBlock! L 23500 18 1 6 72 12 vL16_84

private theorem pL16_72 :
    Nodes.pack ((L.drop 72).take 12) 23500 18 1 6 vL16_84 = vL16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_72 : Nodes.pack (L.drop 72) 23500 18 1 6 0 = vL16_72 :=
  Nodes.suffix (start := 72) (count := 12) qL16_84 pL16_72

private noncomputable def vL16_60 : Nat :=
  fastBlock! L 23500 18 1 6 60 12 vL16_72

private theorem pL16_60 :
    Nodes.pack ((L.drop 60).take 12) 23500 18 1 6 vL16_72 = vL16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_60 : Nodes.pack (L.drop 60) 23500 18 1 6 0 = vL16_60 :=
  Nodes.suffix (start := 60) (count := 12) qL16_72 pL16_60

private noncomputable def vL16_48 : Nat :=
  fastBlock! L 23500 18 1 6 48 12 vL16_60

private theorem pL16_48 :
    Nodes.pack ((L.drop 48).take 12) 23500 18 1 6 vL16_60 = vL16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_48 : Nodes.pack (L.drop 48) 23500 18 1 6 0 = vL16_48 :=
  Nodes.suffix (start := 48) (count := 12) qL16_60 pL16_48

private noncomputable def vL16_36 : Nat :=
  fastBlock! L 23500 18 1 6 36 12 vL16_48

private theorem pL16_36 :
    Nodes.pack ((L.drop 36).take 12) 23500 18 1 6 vL16_48 = vL16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_36 : Nodes.pack (L.drop 36) 23500 18 1 6 0 = vL16_36 :=
  Nodes.suffix (start := 36) (count := 12) qL16_48 pL16_36

private noncomputable def vL16_24 : Nat :=
  fastBlock! L 23500 18 1 6 24 12 vL16_36

private theorem pL16_24 :
    Nodes.pack ((L.drop 24).take 12) 23500 18 1 6 vL16_36 = vL16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_24 : Nodes.pack (L.drop 24) 23500 18 1 6 0 = vL16_24 :=
  Nodes.suffix (start := 24) (count := 12) qL16_36 pL16_24

private noncomputable def vL16_12 : Nat :=
  fastBlock! L 23500 18 1 6 12 12 vL16_24

private theorem pL16_12 :
    Nodes.pack ((L.drop 12).take 12) 23500 18 1 6 vL16_24 = vL16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_12 : Nodes.pack (L.drop 12) 23500 18 1 6 0 = vL16_12 :=
  Nodes.suffix (start := 12) (count := 12) qL16_24 pL16_12

private noncomputable def vL16_0 : Nat :=
  fastBlock! L 23500 18 1 6 0 12 vL16_12

private theorem pL16_0 :
    Nodes.pack (L.take 12) 23500 18 1 6 vL16_12 = vL16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL16_0 : Nodes.pack L 23500 18 1 6 0 = vL16_0 :=
  Nodes.first (count := 12) qL16_12 pL16_0

private noncomputable def vR16_228 : Nat :=
  fastBlock! R 23500 18 1 6 228 5 0

private theorem qR16_228 : Nodes.pack (R.drop 228) 23500 18 1 6 0 = vR16_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR16_216 : Nat :=
  fastBlock! R 23500 18 1 6 216 12 vR16_228

private theorem pR16_216 :
    Nodes.pack ((R.drop 216).take 12) 23500 18 1 6 vR16_228 = vR16_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_216 : Nodes.pack (R.drop 216) 23500 18 1 6 0 = vR16_216 :=
  Nodes.suffix (start := 216) (count := 12) qR16_228 pR16_216

private noncomputable def vR16_204 : Nat :=
  fastBlock! R 23500 18 1 6 204 12 vR16_216

private theorem pR16_204 :
    Nodes.pack ((R.drop 204).take 12) 23500 18 1 6 vR16_216 = vR16_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_204 : Nodes.pack (R.drop 204) 23500 18 1 6 0 = vR16_204 :=
  Nodes.suffix (start := 204) (count := 12) qR16_216 pR16_204

private noncomputable def vR16_192 : Nat :=
  fastBlock! R 23500 18 1 6 192 12 vR16_204

private theorem pR16_192 :
    Nodes.pack ((R.drop 192).take 12) 23500 18 1 6 vR16_204 = vR16_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_192 : Nodes.pack (R.drop 192) 23500 18 1 6 0 = vR16_192 :=
  Nodes.suffix (start := 192) (count := 12) qR16_204 pR16_192

private noncomputable def vR16_180 : Nat :=
  fastBlock! R 23500 18 1 6 180 12 vR16_192

private theorem pR16_180 :
    Nodes.pack ((R.drop 180).take 12) 23500 18 1 6 vR16_192 = vR16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_180 : Nodes.pack (R.drop 180) 23500 18 1 6 0 = vR16_180 :=
  Nodes.suffix (start := 180) (count := 12) qR16_192 pR16_180

private noncomputable def vR16_168 : Nat :=
  fastBlock! R 23500 18 1 6 168 12 vR16_180

private theorem pR16_168 :
    Nodes.pack ((R.drop 168).take 12) 23500 18 1 6 vR16_180 = vR16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_168 : Nodes.pack (R.drop 168) 23500 18 1 6 0 = vR16_168 :=
  Nodes.suffix (start := 168) (count := 12) qR16_180 pR16_168

private noncomputable def vR16_156 : Nat :=
  fastBlock! R 23500 18 1 6 156 12 vR16_168

private theorem pR16_156 :
    Nodes.pack ((R.drop 156).take 12) 23500 18 1 6 vR16_168 = vR16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_156 : Nodes.pack (R.drop 156) 23500 18 1 6 0 = vR16_156 :=
  Nodes.suffix (start := 156) (count := 12) qR16_168 pR16_156

private noncomputable def vR16_144 : Nat :=
  fastBlock! R 23500 18 1 6 144 12 vR16_156

private theorem pR16_144 :
    Nodes.pack ((R.drop 144).take 12) 23500 18 1 6 vR16_156 = vR16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_144 : Nodes.pack (R.drop 144) 23500 18 1 6 0 = vR16_144 :=
  Nodes.suffix (start := 144) (count := 12) qR16_156 pR16_144

private noncomputable def vR16_132 : Nat :=
  fastBlock! R 23500 18 1 6 132 12 vR16_144

private theorem pR16_132 :
    Nodes.pack ((R.drop 132).take 12) 23500 18 1 6 vR16_144 = vR16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_132 : Nodes.pack (R.drop 132) 23500 18 1 6 0 = vR16_132 :=
  Nodes.suffix (start := 132) (count := 12) qR16_144 pR16_132

private noncomputable def vR16_120 : Nat :=
  fastBlock! R 23500 18 1 6 120 12 vR16_132

private theorem pR16_120 :
    Nodes.pack ((R.drop 120).take 12) 23500 18 1 6 vR16_132 = vR16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_120 : Nodes.pack (R.drop 120) 23500 18 1 6 0 = vR16_120 :=
  Nodes.suffix (start := 120) (count := 12) qR16_132 pR16_120

private noncomputable def vR16_108 : Nat :=
  fastBlock! R 23500 18 1 6 108 12 vR16_120

private theorem pR16_108 :
    Nodes.pack ((R.drop 108).take 12) 23500 18 1 6 vR16_120 = vR16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_108 : Nodes.pack (R.drop 108) 23500 18 1 6 0 = vR16_108 :=
  Nodes.suffix (start := 108) (count := 12) qR16_120 pR16_108

private noncomputable def vR16_96 : Nat :=
  fastBlock! R 23500 18 1 6 96 12 vR16_108

private theorem pR16_96 :
    Nodes.pack ((R.drop 96).take 12) 23500 18 1 6 vR16_108 = vR16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_96 : Nodes.pack (R.drop 96) 23500 18 1 6 0 = vR16_96 :=
  Nodes.suffix (start := 96) (count := 12) qR16_108 pR16_96

private noncomputable def vR16_84 : Nat :=
  fastBlock! R 23500 18 1 6 84 12 vR16_96

private theorem pR16_84 :
    Nodes.pack ((R.drop 84).take 12) 23500 18 1 6 vR16_96 = vR16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_84 : Nodes.pack (R.drop 84) 23500 18 1 6 0 = vR16_84 :=
  Nodes.suffix (start := 84) (count := 12) qR16_96 pR16_84

private noncomputable def vR16_72 : Nat :=
  fastBlock! R 23500 18 1 6 72 12 vR16_84

private theorem pR16_72 :
    Nodes.pack ((R.drop 72).take 12) 23500 18 1 6 vR16_84 = vR16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_72 : Nodes.pack (R.drop 72) 23500 18 1 6 0 = vR16_72 :=
  Nodes.suffix (start := 72) (count := 12) qR16_84 pR16_72

private noncomputable def vR16_60 : Nat :=
  fastBlock! R 23500 18 1 6 60 12 vR16_72

private theorem pR16_60 :
    Nodes.pack ((R.drop 60).take 12) 23500 18 1 6 vR16_72 = vR16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_60 : Nodes.pack (R.drop 60) 23500 18 1 6 0 = vR16_60 :=
  Nodes.suffix (start := 60) (count := 12) qR16_72 pR16_60

private noncomputable def vR16_48 : Nat :=
  fastBlock! R 23500 18 1 6 48 12 vR16_60

private theorem pR16_48 :
    Nodes.pack ((R.drop 48).take 12) 23500 18 1 6 vR16_60 = vR16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_48 : Nodes.pack (R.drop 48) 23500 18 1 6 0 = vR16_48 :=
  Nodes.suffix (start := 48) (count := 12) qR16_60 pR16_48

private noncomputable def vR16_36 : Nat :=
  fastBlock! R 23500 18 1 6 36 12 vR16_48

private theorem pR16_36 :
    Nodes.pack ((R.drop 36).take 12) 23500 18 1 6 vR16_48 = vR16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_36 : Nodes.pack (R.drop 36) 23500 18 1 6 0 = vR16_36 :=
  Nodes.suffix (start := 36) (count := 12) qR16_48 pR16_36

private noncomputable def vR16_24 : Nat :=
  fastBlock! R 23500 18 1 6 24 12 vR16_36

private theorem pR16_24 :
    Nodes.pack ((R.drop 24).take 12) 23500 18 1 6 vR16_36 = vR16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_24 : Nodes.pack (R.drop 24) 23500 18 1 6 0 = vR16_24 :=
  Nodes.suffix (start := 24) (count := 12) qR16_36 pR16_24

private noncomputable def vR16_12 : Nat :=
  fastBlock! R 23500 18 1 6 12 12 vR16_24

private theorem pR16_12 :
    Nodes.pack ((R.drop 12).take 12) 23500 18 1 6 vR16_24 = vR16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_12 : Nodes.pack (R.drop 12) 23500 18 1 6 0 = vR16_12 :=
  Nodes.suffix (start := 12) (count := 12) qR16_24 pR16_12

private noncomputable def vR16_0 : Nat :=
  fastBlock! R 23500 18 1 6 0 12 vR16_12

private theorem pR16_0 :
    Nodes.pack (R.take 12) 23500 18 1 6 vR16_12 = vR16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR16_0 : Nodes.pack R 23500 18 1 6 0 = vR16_0 :=
  Nodes.first (count := 12) qR16_12 pR16_0

theorem verifyA16 : Nodes.widePack L 23500 18 1 6 0 = Nodes.widePack R 23500 18 1 6 0 := by
  exact (Nodes.widePack_eq L 23500 18 1 6 0).trans
    (qL16_0.trans ((show vL16_0 = vR16_0 from rfl).trans
      (qR16_0.symm.trans (Nodes.widePack_eq R 23500 18 1 6 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
