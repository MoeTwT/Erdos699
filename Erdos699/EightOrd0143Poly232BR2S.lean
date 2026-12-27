module

public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Smaller Taylor checks for first coordinate 2, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP22_228 : Nat :=
  fastBlock! P 23500 11 2 2 228 5 0

private theorem qP22_228 : Nodes.pack (P.drop 228) 23500 11 2 2 0 = vP22_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP22_216 : Nat :=
  fastBlock! P 23500 11 2 2 216 12 vP22_228

private theorem pP22_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 11 2 2 vP22_228 = vP22_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_216 : Nodes.pack (P.drop 216) 23500 11 2 2 0 = vP22_216 :=
  Nodes.suffix (start := 216) (count := 12) qP22_228 pP22_216

private noncomputable def vP22_204 : Nat :=
  fastBlock! P 23500 11 2 2 204 12 vP22_216

private theorem pP22_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 11 2 2 vP22_216 = vP22_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_204 : Nodes.pack (P.drop 204) 23500 11 2 2 0 = vP22_204 :=
  Nodes.suffix (start := 204) (count := 12) qP22_216 pP22_204

private noncomputable def vP22_192 : Nat :=
  fastBlock! P 23500 11 2 2 192 12 vP22_204

private theorem pP22_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 11 2 2 vP22_204 = vP22_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_192 : Nodes.pack (P.drop 192) 23500 11 2 2 0 = vP22_192 :=
  Nodes.suffix (start := 192) (count := 12) qP22_204 pP22_192

private noncomputable def vP22_180 : Nat :=
  fastBlock! P 23500 11 2 2 180 12 vP22_192

private theorem pP22_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 11 2 2 vP22_192 = vP22_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_180 : Nodes.pack (P.drop 180) 23500 11 2 2 0 = vP22_180 :=
  Nodes.suffix (start := 180) (count := 12) qP22_192 pP22_180

private noncomputable def vP22_168 : Nat :=
  fastBlock! P 23500 11 2 2 168 12 vP22_180

private theorem pP22_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 11 2 2 vP22_180 = vP22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_168 : Nodes.pack (P.drop 168) 23500 11 2 2 0 = vP22_168 :=
  Nodes.suffix (start := 168) (count := 12) qP22_180 pP22_168

private noncomputable def vP22_156 : Nat :=
  fastBlock! P 23500 11 2 2 156 12 vP22_168

private theorem pP22_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 11 2 2 vP22_168 = vP22_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_156 : Nodes.pack (P.drop 156) 23500 11 2 2 0 = vP22_156 :=
  Nodes.suffix (start := 156) (count := 12) qP22_168 pP22_156

private noncomputable def vP22_144 : Nat :=
  fastBlock! P 23500 11 2 2 144 12 vP22_156

private theorem pP22_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 11 2 2 vP22_156 = vP22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_144 : Nodes.pack (P.drop 144) 23500 11 2 2 0 = vP22_144 :=
  Nodes.suffix (start := 144) (count := 12) qP22_156 pP22_144

private noncomputable def vP22_132 : Nat :=
  fastBlock! P 23500 11 2 2 132 12 vP22_144

private theorem pP22_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 11 2 2 vP22_144 = vP22_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_132 : Nodes.pack (P.drop 132) 23500 11 2 2 0 = vP22_132 :=
  Nodes.suffix (start := 132) (count := 12) qP22_144 pP22_132

private noncomputable def vP22_120 : Nat :=
  fastBlock! P 23500 11 2 2 120 12 vP22_132

private theorem pP22_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 11 2 2 vP22_132 = vP22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_120 : Nodes.pack (P.drop 120) 23500 11 2 2 0 = vP22_120 :=
  Nodes.suffix (start := 120) (count := 12) qP22_132 pP22_120

private noncomputable def vP22_108 : Nat :=
  fastBlock! P 23500 11 2 2 108 12 vP22_120

private theorem pP22_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 11 2 2 vP22_120 = vP22_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_108 : Nodes.pack (P.drop 108) 23500 11 2 2 0 = vP22_108 :=
  Nodes.suffix (start := 108) (count := 12) qP22_120 pP22_108

private noncomputable def vP22_96 : Nat :=
  fastBlock! P 23500 11 2 2 96 12 vP22_108

private theorem pP22_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 11 2 2 vP22_108 = vP22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_96 : Nodes.pack (P.drop 96) 23500 11 2 2 0 = vP22_96 :=
  Nodes.suffix (start := 96) (count := 12) qP22_108 pP22_96

private noncomputable def vP22_84 : Nat :=
  fastBlock! P 23500 11 2 2 84 12 vP22_96

private theorem pP22_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 11 2 2 vP22_96 = vP22_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_84 : Nodes.pack (P.drop 84) 23500 11 2 2 0 = vP22_84 :=
  Nodes.suffix (start := 84) (count := 12) qP22_96 pP22_84

private noncomputable def vP22_72 : Nat :=
  fastBlock! P 23500 11 2 2 72 12 vP22_84

private theorem pP22_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 11 2 2 vP22_84 = vP22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_72 : Nodes.pack (P.drop 72) 23500 11 2 2 0 = vP22_72 :=
  Nodes.suffix (start := 72) (count := 12) qP22_84 pP22_72

private noncomputable def vP22_60 : Nat :=
  fastBlock! P 23500 11 2 2 60 12 vP22_72

private theorem pP22_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 11 2 2 vP22_72 = vP22_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_60 : Nodes.pack (P.drop 60) 23500 11 2 2 0 = vP22_60 :=
  Nodes.suffix (start := 60) (count := 12) qP22_72 pP22_60

private noncomputable def vP22_48 : Nat :=
  fastBlock! P 23500 11 2 2 48 12 vP22_60

private theorem pP22_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 11 2 2 vP22_60 = vP22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_48 : Nodes.pack (P.drop 48) 23500 11 2 2 0 = vP22_48 :=
  Nodes.suffix (start := 48) (count := 12) qP22_60 pP22_48

private noncomputable def vP22_36 : Nat :=
  fastBlock! P 23500 11 2 2 36 12 vP22_48

private theorem pP22_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 11 2 2 vP22_48 = vP22_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_36 : Nodes.pack (P.drop 36) 23500 11 2 2 0 = vP22_36 :=
  Nodes.suffix (start := 36) (count := 12) qP22_48 pP22_36

private noncomputable def vP22_24 : Nat :=
  fastBlock! P 23500 11 2 2 24 12 vP22_36

private theorem pP22_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 11 2 2 vP22_36 = vP22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_24 : Nodes.pack (P.drop 24) 23500 11 2 2 0 = vP22_24 :=
  Nodes.suffix (start := 24) (count := 12) qP22_36 pP22_24

private noncomputable def vP22_12 : Nat :=
  fastBlock! P 23500 11 2 2 12 12 vP22_24

private theorem pP22_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 11 2 2 vP22_24 = vP22_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_12 : Nodes.pack (P.drop 12) 23500 11 2 2 0 = vP22_12 :=
  Nodes.suffix (start := 12) (count := 12) qP22_24 pP22_12

private noncomputable def vP22_0 : Nat :=
  fastBlock! P 23500 11 2 2 0 12 vP22_12

private theorem pP22_0 :
    Nodes.pack (P.take 12) 23500 11 2 2 vP22_12 = vP22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP22_0 : Nodes.pack P 23500 11 2 2 0 = vP22_0 :=
  Nodes.first (count := 12) qP22_12 pP22_0

private noncomputable def vQ22_228 : Nat :=
  fastBlock! Q 23500 11 2 2 228 5 0

private theorem qQ22_228 : Nodes.pack (Q.drop 228) 23500 11 2 2 0 = vQ22_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ22_216 : Nat :=
  fastBlock! Q 23500 11 2 2 216 12 vQ22_228

private theorem pQ22_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 11 2 2 vQ22_228 = vQ22_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_216 : Nodes.pack (Q.drop 216) 23500 11 2 2 0 = vQ22_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ22_228 pQ22_216

private noncomputable def vQ22_204 : Nat :=
  fastBlock! Q 23500 11 2 2 204 12 vQ22_216

private theorem pQ22_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 11 2 2 vQ22_216 = vQ22_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_204 : Nodes.pack (Q.drop 204) 23500 11 2 2 0 = vQ22_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ22_216 pQ22_204

private noncomputable def vQ22_192 : Nat :=
  fastBlock! Q 23500 11 2 2 192 12 vQ22_204

private theorem pQ22_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 11 2 2 vQ22_204 = vQ22_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_192 : Nodes.pack (Q.drop 192) 23500 11 2 2 0 = vQ22_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ22_204 pQ22_192

private noncomputable def vQ22_180 : Nat :=
  fastBlock! Q 23500 11 2 2 180 12 vQ22_192

private theorem pQ22_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 11 2 2 vQ22_192 = vQ22_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_180 : Nodes.pack (Q.drop 180) 23500 11 2 2 0 = vQ22_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ22_192 pQ22_180

private noncomputable def vQ22_168 : Nat :=
  fastBlock! Q 23500 11 2 2 168 12 vQ22_180

private theorem pQ22_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 11 2 2 vQ22_180 = vQ22_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_168 : Nodes.pack (Q.drop 168) 23500 11 2 2 0 = vQ22_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ22_180 pQ22_168

private noncomputable def vQ22_156 : Nat :=
  fastBlock! Q 23500 11 2 2 156 12 vQ22_168

private theorem pQ22_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 11 2 2 vQ22_168 = vQ22_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_156 : Nodes.pack (Q.drop 156) 23500 11 2 2 0 = vQ22_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ22_168 pQ22_156

private noncomputable def vQ22_144 : Nat :=
  fastBlock! Q 23500 11 2 2 144 12 vQ22_156

private theorem pQ22_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 11 2 2 vQ22_156 = vQ22_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_144 : Nodes.pack (Q.drop 144) 23500 11 2 2 0 = vQ22_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ22_156 pQ22_144

private noncomputable def vQ22_132 : Nat :=
  fastBlock! Q 23500 11 2 2 132 12 vQ22_144

private theorem pQ22_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 11 2 2 vQ22_144 = vQ22_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_132 : Nodes.pack (Q.drop 132) 23500 11 2 2 0 = vQ22_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ22_144 pQ22_132

private noncomputable def vQ22_120 : Nat :=
  fastBlock! Q 23500 11 2 2 120 12 vQ22_132

private theorem pQ22_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 11 2 2 vQ22_132 = vQ22_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_120 : Nodes.pack (Q.drop 120) 23500 11 2 2 0 = vQ22_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ22_132 pQ22_120

private noncomputable def vQ22_108 : Nat :=
  fastBlock! Q 23500 11 2 2 108 12 vQ22_120

private theorem pQ22_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 11 2 2 vQ22_120 = vQ22_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_108 : Nodes.pack (Q.drop 108) 23500 11 2 2 0 = vQ22_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ22_120 pQ22_108

private noncomputable def vQ22_96 : Nat :=
  fastBlock! Q 23500 11 2 2 96 12 vQ22_108

private theorem pQ22_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 11 2 2 vQ22_108 = vQ22_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_96 : Nodes.pack (Q.drop 96) 23500 11 2 2 0 = vQ22_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ22_108 pQ22_96

private noncomputable def vQ22_84 : Nat :=
  fastBlock! Q 23500 11 2 2 84 12 vQ22_96

private theorem pQ22_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 11 2 2 vQ22_96 = vQ22_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_84 : Nodes.pack (Q.drop 84) 23500 11 2 2 0 = vQ22_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ22_96 pQ22_84

private noncomputable def vQ22_72 : Nat :=
  fastBlock! Q 23500 11 2 2 72 12 vQ22_84

private theorem pQ22_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 11 2 2 vQ22_84 = vQ22_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_72 : Nodes.pack (Q.drop 72) 23500 11 2 2 0 = vQ22_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ22_84 pQ22_72

private noncomputable def vQ22_60 : Nat :=
  fastBlock! Q 23500 11 2 2 60 12 vQ22_72

private theorem pQ22_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 11 2 2 vQ22_72 = vQ22_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_60 : Nodes.pack (Q.drop 60) 23500 11 2 2 0 = vQ22_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ22_72 pQ22_60

private noncomputable def vQ22_48 : Nat :=
  fastBlock! Q 23500 11 2 2 48 12 vQ22_60

private theorem pQ22_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 11 2 2 vQ22_60 = vQ22_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_48 : Nodes.pack (Q.drop 48) 23500 11 2 2 0 = vQ22_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ22_60 pQ22_48

private noncomputable def vQ22_36 : Nat :=
  fastBlock! Q 23500 11 2 2 36 12 vQ22_48

private theorem pQ22_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 11 2 2 vQ22_48 = vQ22_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_36 : Nodes.pack (Q.drop 36) 23500 11 2 2 0 = vQ22_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ22_48 pQ22_36

private noncomputable def vQ22_24 : Nat :=
  fastBlock! Q 23500 11 2 2 24 12 vQ22_36

private theorem pQ22_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 11 2 2 vQ22_36 = vQ22_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_24 : Nodes.pack (Q.drop 24) 23500 11 2 2 0 = vQ22_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ22_36 pQ22_24

private noncomputable def vQ22_12 : Nat :=
  fastBlock! Q 23500 11 2 2 12 12 vQ22_24

private theorem pQ22_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 11 2 2 vQ22_24 = vQ22_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_12 : Nodes.pack (Q.drop 12) 23500 11 2 2 0 = vQ22_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ22_24 pQ22_12

private noncomputable def vQ22_0 : Nat :=
  fastBlock! Q 23500 11 2 2 0 12 vQ22_12

private theorem pQ22_0 :
    Nodes.pack (Q.take 12) 23500 11 2 2 vQ22_12 = vQ22_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ22_0 : Nodes.pack Q 23500 11 2 2 0 = vQ22_0 :=
  Nodes.first (count := 12) qQ22_12 pQ22_0

theorem verifyB22 : Nodes.widePack P 23500 11 2 2 0 = Nodes.widePack Q 23500 11 2 2 0 := by
  exact (Nodes.widePack_eq P 23500 11 2 2 0).trans
    (qP22_0.trans ((show vP22_0 = vQ22_0 from rfl).trans
      (qQ22_0.symm.trans (Nodes.widePack_eq Q 23500 11 2 2 0).symm)))

private noncomputable def vP25_232 : Nat :=
  fastBlock! P 23500 33 2 5 232 1 0

private theorem qP25_232 : Nodes.pack (P.drop 232) 23500 33 2 5 0 = vP25_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP25_224 : Nat :=
  fastBlock! P 23500 33 2 5 224 8 vP25_232

private theorem pP25_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 33 2 5 vP25_232 = vP25_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_224 : Nodes.pack (P.drop 224) 23500 33 2 5 0 = vP25_224 :=
  Nodes.suffix (start := 224) (count := 8) qP25_232 pP25_224

private noncomputable def vP25_216 : Nat :=
  fastBlock! P 23500 33 2 5 216 8 vP25_224

private theorem pP25_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 33 2 5 vP25_224 = vP25_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_216 : Nodes.pack (P.drop 216) 23500 33 2 5 0 = vP25_216 :=
  Nodes.suffix (start := 216) (count := 8) qP25_224 pP25_216

private noncomputable def vP25_208 : Nat :=
  fastBlock! P 23500 33 2 5 208 8 vP25_216

private theorem pP25_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 33 2 5 vP25_216 = vP25_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_208 : Nodes.pack (P.drop 208) 23500 33 2 5 0 = vP25_208 :=
  Nodes.suffix (start := 208) (count := 8) qP25_216 pP25_208

private noncomputable def vP25_200 : Nat :=
  fastBlock! P 23500 33 2 5 200 8 vP25_208

private theorem pP25_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 33 2 5 vP25_208 = vP25_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_200 : Nodes.pack (P.drop 200) 23500 33 2 5 0 = vP25_200 :=
  Nodes.suffix (start := 200) (count := 8) qP25_208 pP25_200

private noncomputable def vP25_192 : Nat :=
  fastBlock! P 23500 33 2 5 192 8 vP25_200

private theorem pP25_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 33 2 5 vP25_200 = vP25_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_192 : Nodes.pack (P.drop 192) 23500 33 2 5 0 = vP25_192 :=
  Nodes.suffix (start := 192) (count := 8) qP25_200 pP25_192

private noncomputable def vP25_184 : Nat :=
  fastBlock! P 23500 33 2 5 184 8 vP25_192

private theorem pP25_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 33 2 5 vP25_192 = vP25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_184 : Nodes.pack (P.drop 184) 23500 33 2 5 0 = vP25_184 :=
  Nodes.suffix (start := 184) (count := 8) qP25_192 pP25_184

private noncomputable def vP25_176 : Nat :=
  fastBlock! P 23500 33 2 5 176 8 vP25_184

private theorem pP25_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 33 2 5 vP25_184 = vP25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_176 : Nodes.pack (P.drop 176) 23500 33 2 5 0 = vP25_176 :=
  Nodes.suffix (start := 176) (count := 8) qP25_184 pP25_176

private noncomputable def vP25_168 : Nat :=
  fastBlock! P 23500 33 2 5 168 8 vP25_176

private theorem pP25_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 33 2 5 vP25_176 = vP25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_168 : Nodes.pack (P.drop 168) 23500 33 2 5 0 = vP25_168 :=
  Nodes.suffix (start := 168) (count := 8) qP25_176 pP25_168

private noncomputable def vP25_160 : Nat :=
  fastBlock! P 23500 33 2 5 160 8 vP25_168

private theorem pP25_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 33 2 5 vP25_168 = vP25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_160 : Nodes.pack (P.drop 160) 23500 33 2 5 0 = vP25_160 :=
  Nodes.suffix (start := 160) (count := 8) qP25_168 pP25_160

private noncomputable def vP25_152 : Nat :=
  fastBlock! P 23500 33 2 5 152 8 vP25_160

private theorem pP25_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 33 2 5 vP25_160 = vP25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_152 : Nodes.pack (P.drop 152) 23500 33 2 5 0 = vP25_152 :=
  Nodes.suffix (start := 152) (count := 8) qP25_160 pP25_152

private noncomputable def vP25_144 : Nat :=
  fastBlock! P 23500 33 2 5 144 8 vP25_152

private theorem pP25_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 33 2 5 vP25_152 = vP25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_144 : Nodes.pack (P.drop 144) 23500 33 2 5 0 = vP25_144 :=
  Nodes.suffix (start := 144) (count := 8) qP25_152 pP25_144

private noncomputable def vP25_136 : Nat :=
  fastBlock! P 23500 33 2 5 136 8 vP25_144

private theorem pP25_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 33 2 5 vP25_144 = vP25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_136 : Nodes.pack (P.drop 136) 23500 33 2 5 0 = vP25_136 :=
  Nodes.suffix (start := 136) (count := 8) qP25_144 pP25_136

private noncomputable def vP25_128 : Nat :=
  fastBlock! P 23500 33 2 5 128 8 vP25_136

private theorem pP25_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 33 2 5 vP25_136 = vP25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_128 : Nodes.pack (P.drop 128) 23500 33 2 5 0 = vP25_128 :=
  Nodes.suffix (start := 128) (count := 8) qP25_136 pP25_128

private noncomputable def vP25_120 : Nat :=
  fastBlock! P 23500 33 2 5 120 8 vP25_128

private theorem pP25_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 33 2 5 vP25_128 = vP25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_120 : Nodes.pack (P.drop 120) 23500 33 2 5 0 = vP25_120 :=
  Nodes.suffix (start := 120) (count := 8) qP25_128 pP25_120

private noncomputable def vP25_112 : Nat :=
  fastBlock! P 23500 33 2 5 112 8 vP25_120

private theorem pP25_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 33 2 5 vP25_120 = vP25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_112 : Nodes.pack (P.drop 112) 23500 33 2 5 0 = vP25_112 :=
  Nodes.suffix (start := 112) (count := 8) qP25_120 pP25_112

private noncomputable def vP25_104 : Nat :=
  fastBlock! P 23500 33 2 5 104 8 vP25_112

private theorem pP25_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 33 2 5 vP25_112 = vP25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_104 : Nodes.pack (P.drop 104) 23500 33 2 5 0 = vP25_104 :=
  Nodes.suffix (start := 104) (count := 8) qP25_112 pP25_104

private noncomputable def vP25_96 : Nat :=
  fastBlock! P 23500 33 2 5 96 8 vP25_104

private theorem pP25_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 33 2 5 vP25_104 = vP25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_96 : Nodes.pack (P.drop 96) 23500 33 2 5 0 = vP25_96 :=
  Nodes.suffix (start := 96) (count := 8) qP25_104 pP25_96

private noncomputable def vP25_88 : Nat :=
  fastBlock! P 23500 33 2 5 88 8 vP25_96

private theorem pP25_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 33 2 5 vP25_96 = vP25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_88 : Nodes.pack (P.drop 88) 23500 33 2 5 0 = vP25_88 :=
  Nodes.suffix (start := 88) (count := 8) qP25_96 pP25_88

private noncomputable def vP25_80 : Nat :=
  fastBlock! P 23500 33 2 5 80 8 vP25_88

private theorem pP25_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 33 2 5 vP25_88 = vP25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_80 : Nodes.pack (P.drop 80) 23500 33 2 5 0 = vP25_80 :=
  Nodes.suffix (start := 80) (count := 8) qP25_88 pP25_80

private noncomputable def vP25_72 : Nat :=
  fastBlock! P 23500 33 2 5 72 8 vP25_80

private theorem pP25_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 33 2 5 vP25_80 = vP25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_72 : Nodes.pack (P.drop 72) 23500 33 2 5 0 = vP25_72 :=
  Nodes.suffix (start := 72) (count := 8) qP25_80 pP25_72

private noncomputable def vP25_64 : Nat :=
  fastBlock! P 23500 33 2 5 64 8 vP25_72

private theorem pP25_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 33 2 5 vP25_72 = vP25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_64 : Nodes.pack (P.drop 64) 23500 33 2 5 0 = vP25_64 :=
  Nodes.suffix (start := 64) (count := 8) qP25_72 pP25_64

private noncomputable def vP25_56 : Nat :=
  fastBlock! P 23500 33 2 5 56 8 vP25_64

private theorem pP25_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 33 2 5 vP25_64 = vP25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_56 : Nodes.pack (P.drop 56) 23500 33 2 5 0 = vP25_56 :=
  Nodes.suffix (start := 56) (count := 8) qP25_64 pP25_56

private noncomputable def vP25_48 : Nat :=
  fastBlock! P 23500 33 2 5 48 8 vP25_56

private theorem pP25_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 33 2 5 vP25_56 = vP25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_48 : Nodes.pack (P.drop 48) 23500 33 2 5 0 = vP25_48 :=
  Nodes.suffix (start := 48) (count := 8) qP25_56 pP25_48

private noncomputable def vP25_40 : Nat :=
  fastBlock! P 23500 33 2 5 40 8 vP25_48

private theorem pP25_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 33 2 5 vP25_48 = vP25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_40 : Nodes.pack (P.drop 40) 23500 33 2 5 0 = vP25_40 :=
  Nodes.suffix (start := 40) (count := 8) qP25_48 pP25_40

private noncomputable def vP25_32 : Nat :=
  fastBlock! P 23500 33 2 5 32 8 vP25_40

private theorem pP25_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 33 2 5 vP25_40 = vP25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_32 : Nodes.pack (P.drop 32) 23500 33 2 5 0 = vP25_32 :=
  Nodes.suffix (start := 32) (count := 8) qP25_40 pP25_32

private noncomputable def vP25_24 : Nat :=
  fastBlock! P 23500 33 2 5 24 8 vP25_32

private theorem pP25_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 33 2 5 vP25_32 = vP25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_24 : Nodes.pack (P.drop 24) 23500 33 2 5 0 = vP25_24 :=
  Nodes.suffix (start := 24) (count := 8) qP25_32 pP25_24

private noncomputable def vP25_16 : Nat :=
  fastBlock! P 23500 33 2 5 16 8 vP25_24

private theorem pP25_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 33 2 5 vP25_24 = vP25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_16 : Nodes.pack (P.drop 16) 23500 33 2 5 0 = vP25_16 :=
  Nodes.suffix (start := 16) (count := 8) qP25_24 pP25_16

private noncomputable def vP25_8 : Nat :=
  fastBlock! P 23500 33 2 5 8 8 vP25_16

private theorem pP25_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 33 2 5 vP25_16 = vP25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_8 : Nodes.pack (P.drop 8) 23500 33 2 5 0 = vP25_8 :=
  Nodes.suffix (start := 8) (count := 8) qP25_16 pP25_8

private noncomputable def vP25_0 : Nat :=
  fastBlock! P 23500 33 2 5 0 8 vP25_8

private theorem pP25_0 :
    Nodes.pack (P.take 8) 23500 33 2 5 vP25_8 = vP25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP25_0 : Nodes.pack P 23500 33 2 5 0 = vP25_0 :=
  Nodes.first (count := 8) qP25_8 pP25_0

private noncomputable def vQ25_232 : Nat :=
  fastBlock! Q 23500 33 2 5 232 1 0

private theorem qQ25_232 : Nodes.pack (Q.drop 232) 23500 33 2 5 0 = vQ25_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ25_224 : Nat :=
  fastBlock! Q 23500 33 2 5 224 8 vQ25_232

private theorem pQ25_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 33 2 5 vQ25_232 = vQ25_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_224 : Nodes.pack (Q.drop 224) 23500 33 2 5 0 = vQ25_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ25_232 pQ25_224

private noncomputable def vQ25_216 : Nat :=
  fastBlock! Q 23500 33 2 5 216 8 vQ25_224

private theorem pQ25_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 33 2 5 vQ25_224 = vQ25_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_216 : Nodes.pack (Q.drop 216) 23500 33 2 5 0 = vQ25_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ25_224 pQ25_216

private noncomputable def vQ25_208 : Nat :=
  fastBlock! Q 23500 33 2 5 208 8 vQ25_216

private theorem pQ25_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 33 2 5 vQ25_216 = vQ25_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_208 : Nodes.pack (Q.drop 208) 23500 33 2 5 0 = vQ25_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ25_216 pQ25_208

private noncomputable def vQ25_200 : Nat :=
  fastBlock! Q 23500 33 2 5 200 8 vQ25_208

private theorem pQ25_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 33 2 5 vQ25_208 = vQ25_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_200 : Nodes.pack (Q.drop 200) 23500 33 2 5 0 = vQ25_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ25_208 pQ25_200

private noncomputable def vQ25_192 : Nat :=
  fastBlock! Q 23500 33 2 5 192 8 vQ25_200

private theorem pQ25_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 33 2 5 vQ25_200 = vQ25_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_192 : Nodes.pack (Q.drop 192) 23500 33 2 5 0 = vQ25_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ25_200 pQ25_192

private noncomputable def vQ25_184 : Nat :=
  fastBlock! Q 23500 33 2 5 184 8 vQ25_192

private theorem pQ25_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 33 2 5 vQ25_192 = vQ25_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_184 : Nodes.pack (Q.drop 184) 23500 33 2 5 0 = vQ25_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ25_192 pQ25_184

private noncomputable def vQ25_176 : Nat :=
  fastBlock! Q 23500 33 2 5 176 8 vQ25_184

private theorem pQ25_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 33 2 5 vQ25_184 = vQ25_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_176 : Nodes.pack (Q.drop 176) 23500 33 2 5 0 = vQ25_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ25_184 pQ25_176

private noncomputable def vQ25_168 : Nat :=
  fastBlock! Q 23500 33 2 5 168 8 vQ25_176

private theorem pQ25_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 33 2 5 vQ25_176 = vQ25_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_168 : Nodes.pack (Q.drop 168) 23500 33 2 5 0 = vQ25_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ25_176 pQ25_168

private noncomputable def vQ25_160 : Nat :=
  fastBlock! Q 23500 33 2 5 160 8 vQ25_168

private theorem pQ25_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 33 2 5 vQ25_168 = vQ25_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_160 : Nodes.pack (Q.drop 160) 23500 33 2 5 0 = vQ25_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ25_168 pQ25_160

private noncomputable def vQ25_152 : Nat :=
  fastBlock! Q 23500 33 2 5 152 8 vQ25_160

private theorem pQ25_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 33 2 5 vQ25_160 = vQ25_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_152 : Nodes.pack (Q.drop 152) 23500 33 2 5 0 = vQ25_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ25_160 pQ25_152

private noncomputable def vQ25_144 : Nat :=
  fastBlock! Q 23500 33 2 5 144 8 vQ25_152

private theorem pQ25_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 33 2 5 vQ25_152 = vQ25_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_144 : Nodes.pack (Q.drop 144) 23500 33 2 5 0 = vQ25_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ25_152 pQ25_144

private noncomputable def vQ25_136 : Nat :=
  fastBlock! Q 23500 33 2 5 136 8 vQ25_144

private theorem pQ25_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 33 2 5 vQ25_144 = vQ25_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_136 : Nodes.pack (Q.drop 136) 23500 33 2 5 0 = vQ25_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ25_144 pQ25_136

private noncomputable def vQ25_128 : Nat :=
  fastBlock! Q 23500 33 2 5 128 8 vQ25_136

private theorem pQ25_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 33 2 5 vQ25_136 = vQ25_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_128 : Nodes.pack (Q.drop 128) 23500 33 2 5 0 = vQ25_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ25_136 pQ25_128

private noncomputable def vQ25_120 : Nat :=
  fastBlock! Q 23500 33 2 5 120 8 vQ25_128

private theorem pQ25_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 33 2 5 vQ25_128 = vQ25_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_120 : Nodes.pack (Q.drop 120) 23500 33 2 5 0 = vQ25_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ25_128 pQ25_120

private noncomputable def vQ25_112 : Nat :=
  fastBlock! Q 23500 33 2 5 112 8 vQ25_120

private theorem pQ25_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 33 2 5 vQ25_120 = vQ25_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_112 : Nodes.pack (Q.drop 112) 23500 33 2 5 0 = vQ25_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ25_120 pQ25_112

private noncomputable def vQ25_104 : Nat :=
  fastBlock! Q 23500 33 2 5 104 8 vQ25_112

private theorem pQ25_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 33 2 5 vQ25_112 = vQ25_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_104 : Nodes.pack (Q.drop 104) 23500 33 2 5 0 = vQ25_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ25_112 pQ25_104

private noncomputable def vQ25_96 : Nat :=
  fastBlock! Q 23500 33 2 5 96 8 vQ25_104

private theorem pQ25_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 33 2 5 vQ25_104 = vQ25_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_96 : Nodes.pack (Q.drop 96) 23500 33 2 5 0 = vQ25_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ25_104 pQ25_96

private noncomputable def vQ25_88 : Nat :=
  fastBlock! Q 23500 33 2 5 88 8 vQ25_96

private theorem pQ25_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 33 2 5 vQ25_96 = vQ25_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_88 : Nodes.pack (Q.drop 88) 23500 33 2 5 0 = vQ25_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ25_96 pQ25_88

private noncomputable def vQ25_80 : Nat :=
  fastBlock! Q 23500 33 2 5 80 8 vQ25_88

private theorem pQ25_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 33 2 5 vQ25_88 = vQ25_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_80 : Nodes.pack (Q.drop 80) 23500 33 2 5 0 = vQ25_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ25_88 pQ25_80

private noncomputable def vQ25_72 : Nat :=
  fastBlock! Q 23500 33 2 5 72 8 vQ25_80

private theorem pQ25_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 33 2 5 vQ25_80 = vQ25_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_72 : Nodes.pack (Q.drop 72) 23500 33 2 5 0 = vQ25_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ25_80 pQ25_72

private noncomputable def vQ25_64 : Nat :=
  fastBlock! Q 23500 33 2 5 64 8 vQ25_72

private theorem pQ25_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 33 2 5 vQ25_72 = vQ25_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_64 : Nodes.pack (Q.drop 64) 23500 33 2 5 0 = vQ25_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ25_72 pQ25_64

private noncomputable def vQ25_56 : Nat :=
  fastBlock! Q 23500 33 2 5 56 8 vQ25_64

private theorem pQ25_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 33 2 5 vQ25_64 = vQ25_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_56 : Nodes.pack (Q.drop 56) 23500 33 2 5 0 = vQ25_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ25_64 pQ25_56

private noncomputable def vQ25_48 : Nat :=
  fastBlock! Q 23500 33 2 5 48 8 vQ25_56

private theorem pQ25_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 33 2 5 vQ25_56 = vQ25_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_48 : Nodes.pack (Q.drop 48) 23500 33 2 5 0 = vQ25_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ25_56 pQ25_48

private noncomputable def vQ25_40 : Nat :=
  fastBlock! Q 23500 33 2 5 40 8 vQ25_48

private theorem pQ25_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 33 2 5 vQ25_48 = vQ25_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_40 : Nodes.pack (Q.drop 40) 23500 33 2 5 0 = vQ25_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ25_48 pQ25_40

private noncomputable def vQ25_32 : Nat :=
  fastBlock! Q 23500 33 2 5 32 8 vQ25_40

private theorem pQ25_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 33 2 5 vQ25_40 = vQ25_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_32 : Nodes.pack (Q.drop 32) 23500 33 2 5 0 = vQ25_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ25_40 pQ25_32

private noncomputable def vQ25_24 : Nat :=
  fastBlock! Q 23500 33 2 5 24 8 vQ25_32

private theorem pQ25_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 33 2 5 vQ25_32 = vQ25_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_24 : Nodes.pack (Q.drop 24) 23500 33 2 5 0 = vQ25_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ25_32 pQ25_24

private noncomputable def vQ25_16 : Nat :=
  fastBlock! Q 23500 33 2 5 16 8 vQ25_24

private theorem pQ25_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 33 2 5 vQ25_24 = vQ25_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_16 : Nodes.pack (Q.drop 16) 23500 33 2 5 0 = vQ25_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ25_24 pQ25_16

private noncomputable def vQ25_8 : Nat :=
  fastBlock! Q 23500 33 2 5 8 8 vQ25_16

private theorem pQ25_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 33 2 5 vQ25_16 = vQ25_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_8 : Nodes.pack (Q.drop 8) 23500 33 2 5 0 = vQ25_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ25_16 pQ25_8

private noncomputable def vQ25_0 : Nat :=
  fastBlock! Q 23500 33 2 5 0 8 vQ25_8

private theorem pQ25_0 :
    Nodes.pack (Q.take 8) 23500 33 2 5 vQ25_8 = vQ25_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ25_0 : Nodes.pack Q 23500 33 2 5 0 = vQ25_0 :=
  Nodes.first (count := 8) qQ25_8 pQ25_0

theorem verifyB25 : Nodes.widePack P 23500 33 2 5 0 = Nodes.widePack Q 23500 33 2 5 0 := by
  exact (Nodes.widePack_eq P 23500 33 2 5 0).trans
    (qP25_0.trans ((show vP25_0 = vQ25_0 from rfl).trans
      (qQ25_0.symm.trans (Nodes.widePack_eq Q 23500 33 2 5 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
