module

public import Erdos699.EightOrd0143Poly232BR1T4
public import Erdos699.EightSymmetricFast
public import Erdos699.EightOrd0143Poly232BData

/-!
# Smaller Taylor checks for first coordinate 1, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0143.P232
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP12_228 : Nat :=
  fastBlock! P 23500 13 1 2 228 5 0

private theorem qP12_228 : Nodes.pack (P.drop 228) 23500 13 1 2 0 = vP12_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP12_216 : Nat :=
  fastBlock! P 23500 13 1 2 216 12 vP12_228

private theorem pP12_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 13 1 2 vP12_228 = vP12_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_216 : Nodes.pack (P.drop 216) 23500 13 1 2 0 = vP12_216 :=
  Nodes.suffix (start := 216) (count := 12) qP12_228 pP12_216

private noncomputable def vP12_204 : Nat :=
  fastBlock! P 23500 13 1 2 204 12 vP12_216

private theorem pP12_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 13 1 2 vP12_216 = vP12_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_204 : Nodes.pack (P.drop 204) 23500 13 1 2 0 = vP12_204 :=
  Nodes.suffix (start := 204) (count := 12) qP12_216 pP12_204

private noncomputable def vP12_192 : Nat :=
  fastBlock! P 23500 13 1 2 192 12 vP12_204

private theorem pP12_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 13 1 2 vP12_204 = vP12_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_192 : Nodes.pack (P.drop 192) 23500 13 1 2 0 = vP12_192 :=
  Nodes.suffix (start := 192) (count := 12) qP12_204 pP12_192

private noncomputable def vP12_180 : Nat :=
  fastBlock! P 23500 13 1 2 180 12 vP12_192

private theorem pP12_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 13 1 2 vP12_192 = vP12_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_180 : Nodes.pack (P.drop 180) 23500 13 1 2 0 = vP12_180 :=
  Nodes.suffix (start := 180) (count := 12) qP12_192 pP12_180

private noncomputable def vP12_168 : Nat :=
  fastBlock! P 23500 13 1 2 168 12 vP12_180

private theorem pP12_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 13 1 2 vP12_180 = vP12_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_168 : Nodes.pack (P.drop 168) 23500 13 1 2 0 = vP12_168 :=
  Nodes.suffix (start := 168) (count := 12) qP12_180 pP12_168

private noncomputable def vP12_156 : Nat :=
  fastBlock! P 23500 13 1 2 156 12 vP12_168

private theorem pP12_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 13 1 2 vP12_168 = vP12_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_156 : Nodes.pack (P.drop 156) 23500 13 1 2 0 = vP12_156 :=
  Nodes.suffix (start := 156) (count := 12) qP12_168 pP12_156

private noncomputable def vP12_144 : Nat :=
  fastBlock! P 23500 13 1 2 144 12 vP12_156

private theorem pP12_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 13 1 2 vP12_156 = vP12_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_144 : Nodes.pack (P.drop 144) 23500 13 1 2 0 = vP12_144 :=
  Nodes.suffix (start := 144) (count := 12) qP12_156 pP12_144

private noncomputable def vP12_132 : Nat :=
  fastBlock! P 23500 13 1 2 132 12 vP12_144

private theorem pP12_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 13 1 2 vP12_144 = vP12_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_132 : Nodes.pack (P.drop 132) 23500 13 1 2 0 = vP12_132 :=
  Nodes.suffix (start := 132) (count := 12) qP12_144 pP12_132

private noncomputable def vP12_120 : Nat :=
  fastBlock! P 23500 13 1 2 120 12 vP12_132

private theorem pP12_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 13 1 2 vP12_132 = vP12_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_120 : Nodes.pack (P.drop 120) 23500 13 1 2 0 = vP12_120 :=
  Nodes.suffix (start := 120) (count := 12) qP12_132 pP12_120

private noncomputable def vP12_108 : Nat :=
  fastBlock! P 23500 13 1 2 108 12 vP12_120

private theorem pP12_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 13 1 2 vP12_120 = vP12_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_108 : Nodes.pack (P.drop 108) 23500 13 1 2 0 = vP12_108 :=
  Nodes.suffix (start := 108) (count := 12) qP12_120 pP12_108

private noncomputable def vP12_96 : Nat :=
  fastBlock! P 23500 13 1 2 96 12 vP12_108

private theorem pP12_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 13 1 2 vP12_108 = vP12_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_96 : Nodes.pack (P.drop 96) 23500 13 1 2 0 = vP12_96 :=
  Nodes.suffix (start := 96) (count := 12) qP12_108 pP12_96

private noncomputable def vP12_84 : Nat :=
  fastBlock! P 23500 13 1 2 84 12 vP12_96

private theorem pP12_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 13 1 2 vP12_96 = vP12_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_84 : Nodes.pack (P.drop 84) 23500 13 1 2 0 = vP12_84 :=
  Nodes.suffix (start := 84) (count := 12) qP12_96 pP12_84

private noncomputable def vP12_72 : Nat :=
  fastBlock! P 23500 13 1 2 72 12 vP12_84

private theorem pP12_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 13 1 2 vP12_84 = vP12_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_72 : Nodes.pack (P.drop 72) 23500 13 1 2 0 = vP12_72 :=
  Nodes.suffix (start := 72) (count := 12) qP12_84 pP12_72

private noncomputable def vP12_60 : Nat :=
  fastBlock! P 23500 13 1 2 60 12 vP12_72

private theorem pP12_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 13 1 2 vP12_72 = vP12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_60 : Nodes.pack (P.drop 60) 23500 13 1 2 0 = vP12_60 :=
  Nodes.suffix (start := 60) (count := 12) qP12_72 pP12_60

private noncomputable def vP12_48 : Nat :=
  fastBlock! P 23500 13 1 2 48 12 vP12_60

private theorem pP12_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 13 1 2 vP12_60 = vP12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_48 : Nodes.pack (P.drop 48) 23500 13 1 2 0 = vP12_48 :=
  Nodes.suffix (start := 48) (count := 12) qP12_60 pP12_48

private noncomputable def vP12_36 : Nat :=
  fastBlock! P 23500 13 1 2 36 12 vP12_48

private theorem pP12_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 13 1 2 vP12_48 = vP12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_36 : Nodes.pack (P.drop 36) 23500 13 1 2 0 = vP12_36 :=
  Nodes.suffix (start := 36) (count := 12) qP12_48 pP12_36

private noncomputable def vP12_24 : Nat :=
  fastBlock! P 23500 13 1 2 24 12 vP12_36

private theorem pP12_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 13 1 2 vP12_36 = vP12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_24 : Nodes.pack (P.drop 24) 23500 13 1 2 0 = vP12_24 :=
  Nodes.suffix (start := 24) (count := 12) qP12_36 pP12_24

private noncomputable def vP12_12 : Nat :=
  fastBlock! P 23500 13 1 2 12 12 vP12_24

private theorem pP12_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 13 1 2 vP12_24 = vP12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_12 : Nodes.pack (P.drop 12) 23500 13 1 2 0 = vP12_12 :=
  Nodes.suffix (start := 12) (count := 12) qP12_24 pP12_12

private noncomputable def vP12_0 : Nat :=
  fastBlock! P 23500 13 1 2 0 12 vP12_12

private theorem pP12_0 :
    Nodes.pack (P.take 12) 23500 13 1 2 vP12_12 = vP12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_0 : Nodes.pack P 23500 13 1 2 0 = vP12_0 :=
  Nodes.first (count := 12) qP12_12 pP12_0

private noncomputable def vQ12_228 : Nat :=
  fastBlock! Q 23500 13 1 2 228 5 0

private theorem qQ12_228 : Nodes.pack (Q.drop 228) 23500 13 1 2 0 = vQ12_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ12_216 : Nat :=
  fastBlock! Q 23500 13 1 2 216 12 vQ12_228

private theorem pQ12_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 13 1 2 vQ12_228 = vQ12_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_216 : Nodes.pack (Q.drop 216) 23500 13 1 2 0 = vQ12_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ12_228 pQ12_216

private noncomputable def vQ12_204 : Nat :=
  fastBlock! Q 23500 13 1 2 204 12 vQ12_216

private theorem pQ12_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 13 1 2 vQ12_216 = vQ12_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_204 : Nodes.pack (Q.drop 204) 23500 13 1 2 0 = vQ12_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ12_216 pQ12_204

private noncomputable def vQ12_192 : Nat :=
  fastBlock! Q 23500 13 1 2 192 12 vQ12_204

private theorem pQ12_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 13 1 2 vQ12_204 = vQ12_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_192 : Nodes.pack (Q.drop 192) 23500 13 1 2 0 = vQ12_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ12_204 pQ12_192

private noncomputable def vQ12_180 : Nat :=
  fastBlock! Q 23500 13 1 2 180 12 vQ12_192

private theorem pQ12_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 13 1 2 vQ12_192 = vQ12_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_180 : Nodes.pack (Q.drop 180) 23500 13 1 2 0 = vQ12_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ12_192 pQ12_180

private noncomputable def vQ12_168 : Nat :=
  fastBlock! Q 23500 13 1 2 168 12 vQ12_180

private theorem pQ12_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 13 1 2 vQ12_180 = vQ12_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_168 : Nodes.pack (Q.drop 168) 23500 13 1 2 0 = vQ12_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ12_180 pQ12_168

private noncomputable def vQ12_156 : Nat :=
  fastBlock! Q 23500 13 1 2 156 12 vQ12_168

private theorem pQ12_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 13 1 2 vQ12_168 = vQ12_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_156 : Nodes.pack (Q.drop 156) 23500 13 1 2 0 = vQ12_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ12_168 pQ12_156

private noncomputable def vQ12_144 : Nat :=
  fastBlock! Q 23500 13 1 2 144 12 vQ12_156

private theorem pQ12_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 13 1 2 vQ12_156 = vQ12_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_144 : Nodes.pack (Q.drop 144) 23500 13 1 2 0 = vQ12_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ12_156 pQ12_144

private noncomputable def vQ12_132 : Nat :=
  fastBlock! Q 23500 13 1 2 132 12 vQ12_144

private theorem pQ12_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 13 1 2 vQ12_144 = vQ12_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_132 : Nodes.pack (Q.drop 132) 23500 13 1 2 0 = vQ12_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ12_144 pQ12_132

private noncomputable def vQ12_120 : Nat :=
  fastBlock! Q 23500 13 1 2 120 12 vQ12_132

private theorem pQ12_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 13 1 2 vQ12_132 = vQ12_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_120 : Nodes.pack (Q.drop 120) 23500 13 1 2 0 = vQ12_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ12_132 pQ12_120

private noncomputable def vQ12_108 : Nat :=
  fastBlock! Q 23500 13 1 2 108 12 vQ12_120

private theorem pQ12_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 13 1 2 vQ12_120 = vQ12_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_108 : Nodes.pack (Q.drop 108) 23500 13 1 2 0 = vQ12_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ12_120 pQ12_108

private noncomputable def vQ12_96 : Nat :=
  fastBlock! Q 23500 13 1 2 96 12 vQ12_108

private theorem pQ12_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 13 1 2 vQ12_108 = vQ12_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_96 : Nodes.pack (Q.drop 96) 23500 13 1 2 0 = vQ12_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ12_108 pQ12_96

private noncomputable def vQ12_84 : Nat :=
  fastBlock! Q 23500 13 1 2 84 12 vQ12_96

private theorem pQ12_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 13 1 2 vQ12_96 = vQ12_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_84 : Nodes.pack (Q.drop 84) 23500 13 1 2 0 = vQ12_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ12_96 pQ12_84

private noncomputable def vQ12_72 : Nat :=
  fastBlock! Q 23500 13 1 2 72 12 vQ12_84

private theorem pQ12_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 13 1 2 vQ12_84 = vQ12_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_72 : Nodes.pack (Q.drop 72) 23500 13 1 2 0 = vQ12_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ12_84 pQ12_72

private noncomputable def vQ12_60 : Nat :=
  fastBlock! Q 23500 13 1 2 60 12 vQ12_72

private theorem pQ12_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 13 1 2 vQ12_72 = vQ12_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_60 : Nodes.pack (Q.drop 60) 23500 13 1 2 0 = vQ12_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ12_72 pQ12_60

private noncomputable def vQ12_48 : Nat :=
  fastBlock! Q 23500 13 1 2 48 12 vQ12_60

private theorem pQ12_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 13 1 2 vQ12_60 = vQ12_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_48 : Nodes.pack (Q.drop 48) 23500 13 1 2 0 = vQ12_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ12_60 pQ12_48

private noncomputable def vQ12_36 : Nat :=
  fastBlock! Q 23500 13 1 2 36 12 vQ12_48

private theorem pQ12_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 13 1 2 vQ12_48 = vQ12_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_36 : Nodes.pack (Q.drop 36) 23500 13 1 2 0 = vQ12_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ12_48 pQ12_36

private noncomputable def vQ12_24 : Nat :=
  fastBlock! Q 23500 13 1 2 24 12 vQ12_36

private theorem pQ12_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 13 1 2 vQ12_36 = vQ12_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_24 : Nodes.pack (Q.drop 24) 23500 13 1 2 0 = vQ12_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ12_36 pQ12_24

private noncomputable def vQ12_12 : Nat :=
  fastBlock! Q 23500 13 1 2 12 12 vQ12_24

private theorem pQ12_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 13 1 2 vQ12_24 = vQ12_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_12 : Nodes.pack (Q.drop 12) 23500 13 1 2 0 = vQ12_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ12_24 pQ12_12

private noncomputable def vQ12_0 : Nat :=
  fastBlock! Q 23500 13 1 2 0 12 vQ12_12

private theorem pQ12_0 :
    Nodes.pack (Q.take 12) 23500 13 1 2 vQ12_12 = vQ12_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_0 : Nodes.pack Q 23500 13 1 2 0 = vQ12_0 :=
  Nodes.first (count := 12) qQ12_12 pQ12_0

theorem verifyB12 : Nodes.widePack P 23500 13 1 2 0 = Nodes.widePack Q 23500 13 1 2 0 := by
  exact (Nodes.widePack_eq P 23500 13 1 2 0).trans
    (qP12_0.trans ((show vP12_0 = vQ12_0 from rfl).trans
      (qQ12_0.symm.trans (Nodes.widePack_eq Q 23500 13 1 2 0).symm)))

private noncomputable def vP13_228 : Nat :=
  fastBlock! P 23500 21 1 3 228 5 0

private theorem qP13_228 : Nodes.pack (P.drop 228) 23500 21 1 3 0 = vP13_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP13_216 : Nat :=
  fastBlock! P 23500 21 1 3 216 12 vP13_228

private theorem pP13_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 21 1 3 vP13_228 = vP13_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_216 : Nodes.pack (P.drop 216) 23500 21 1 3 0 = vP13_216 :=
  Nodes.suffix (start := 216) (count := 12) qP13_228 pP13_216

private noncomputable def vP13_204 : Nat :=
  fastBlock! P 23500 21 1 3 204 12 vP13_216

private theorem pP13_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 21 1 3 vP13_216 = vP13_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_204 : Nodes.pack (P.drop 204) 23500 21 1 3 0 = vP13_204 :=
  Nodes.suffix (start := 204) (count := 12) qP13_216 pP13_204

private noncomputable def vP13_192 : Nat :=
  fastBlock! P 23500 21 1 3 192 12 vP13_204

private theorem pP13_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 21 1 3 vP13_204 = vP13_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_192 : Nodes.pack (P.drop 192) 23500 21 1 3 0 = vP13_192 :=
  Nodes.suffix (start := 192) (count := 12) qP13_204 pP13_192

private noncomputable def vP13_180 : Nat :=
  fastBlock! P 23500 21 1 3 180 12 vP13_192

private theorem pP13_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 21 1 3 vP13_192 = vP13_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_180 : Nodes.pack (P.drop 180) 23500 21 1 3 0 = vP13_180 :=
  Nodes.suffix (start := 180) (count := 12) qP13_192 pP13_180

private noncomputable def vP13_168 : Nat :=
  fastBlock! P 23500 21 1 3 168 12 vP13_180

private theorem pP13_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 21 1 3 vP13_180 = vP13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_168 : Nodes.pack (P.drop 168) 23500 21 1 3 0 = vP13_168 :=
  Nodes.suffix (start := 168) (count := 12) qP13_180 pP13_168

private noncomputable def vP13_156 : Nat :=
  fastBlock! P 23500 21 1 3 156 12 vP13_168

private theorem pP13_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 21 1 3 vP13_168 = vP13_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_156 : Nodes.pack (P.drop 156) 23500 21 1 3 0 = vP13_156 :=
  Nodes.suffix (start := 156) (count := 12) qP13_168 pP13_156

private noncomputable def vP13_144 : Nat :=
  fastBlock! P 23500 21 1 3 144 12 vP13_156

private theorem pP13_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 21 1 3 vP13_156 = vP13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_144 : Nodes.pack (P.drop 144) 23500 21 1 3 0 = vP13_144 :=
  Nodes.suffix (start := 144) (count := 12) qP13_156 pP13_144

private noncomputable def vP13_132 : Nat :=
  fastBlock! P 23500 21 1 3 132 12 vP13_144

private theorem pP13_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 21 1 3 vP13_144 = vP13_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_132 : Nodes.pack (P.drop 132) 23500 21 1 3 0 = vP13_132 :=
  Nodes.suffix (start := 132) (count := 12) qP13_144 pP13_132

private noncomputable def vP13_120 : Nat :=
  fastBlock! P 23500 21 1 3 120 12 vP13_132

private theorem pP13_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 21 1 3 vP13_132 = vP13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_120 : Nodes.pack (P.drop 120) 23500 21 1 3 0 = vP13_120 :=
  Nodes.suffix (start := 120) (count := 12) qP13_132 pP13_120

private noncomputable def vP13_108 : Nat :=
  fastBlock! P 23500 21 1 3 108 12 vP13_120

private theorem pP13_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 21 1 3 vP13_120 = vP13_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_108 : Nodes.pack (P.drop 108) 23500 21 1 3 0 = vP13_108 :=
  Nodes.suffix (start := 108) (count := 12) qP13_120 pP13_108

private noncomputable def vP13_96 : Nat :=
  fastBlock! P 23500 21 1 3 96 12 vP13_108

private theorem pP13_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 21 1 3 vP13_108 = vP13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_96 : Nodes.pack (P.drop 96) 23500 21 1 3 0 = vP13_96 :=
  Nodes.suffix (start := 96) (count := 12) qP13_108 pP13_96

private noncomputable def vP13_84 : Nat :=
  fastBlock! P 23500 21 1 3 84 12 vP13_96

private theorem pP13_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 21 1 3 vP13_96 = vP13_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_84 : Nodes.pack (P.drop 84) 23500 21 1 3 0 = vP13_84 :=
  Nodes.suffix (start := 84) (count := 12) qP13_96 pP13_84

private noncomputable def vP13_72 : Nat :=
  fastBlock! P 23500 21 1 3 72 12 vP13_84

private theorem pP13_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 21 1 3 vP13_84 = vP13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_72 : Nodes.pack (P.drop 72) 23500 21 1 3 0 = vP13_72 :=
  Nodes.suffix (start := 72) (count := 12) qP13_84 pP13_72

private noncomputable def vP13_60 : Nat :=
  fastBlock! P 23500 21 1 3 60 12 vP13_72

private theorem pP13_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 21 1 3 vP13_72 = vP13_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_60 : Nodes.pack (P.drop 60) 23500 21 1 3 0 = vP13_60 :=
  Nodes.suffix (start := 60) (count := 12) qP13_72 pP13_60

private noncomputable def vP13_48 : Nat :=
  fastBlock! P 23500 21 1 3 48 12 vP13_60

private theorem pP13_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 21 1 3 vP13_60 = vP13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_48 : Nodes.pack (P.drop 48) 23500 21 1 3 0 = vP13_48 :=
  Nodes.suffix (start := 48) (count := 12) qP13_60 pP13_48

private noncomputable def vP13_36 : Nat :=
  fastBlock! P 23500 21 1 3 36 12 vP13_48

private theorem pP13_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 21 1 3 vP13_48 = vP13_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_36 : Nodes.pack (P.drop 36) 23500 21 1 3 0 = vP13_36 :=
  Nodes.suffix (start := 36) (count := 12) qP13_48 pP13_36

private noncomputable def vP13_24 : Nat :=
  fastBlock! P 23500 21 1 3 24 12 vP13_36

private theorem pP13_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 21 1 3 vP13_36 = vP13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_24 : Nodes.pack (P.drop 24) 23500 21 1 3 0 = vP13_24 :=
  Nodes.suffix (start := 24) (count := 12) qP13_36 pP13_24

private noncomputable def vP13_12 : Nat :=
  fastBlock! P 23500 21 1 3 12 12 vP13_24

private theorem pP13_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 21 1 3 vP13_24 = vP13_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_12 : Nodes.pack (P.drop 12) 23500 21 1 3 0 = vP13_12 :=
  Nodes.suffix (start := 12) (count := 12) qP13_24 pP13_12

private noncomputable def vP13_0 : Nat :=
  fastBlock! P 23500 21 1 3 0 12 vP13_12

private theorem pP13_0 :
    Nodes.pack (P.take 12) 23500 21 1 3 vP13_12 = vP13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP13_0 : Nodes.pack P 23500 21 1 3 0 = vP13_0 :=
  Nodes.first (count := 12) qP13_12 pP13_0

private noncomputable def vQ13_228 : Nat :=
  fastBlock! Q 23500 21 1 3 228 5 0

private theorem qQ13_228 : Nodes.pack (Q.drop 228) 23500 21 1 3 0 = vQ13_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ13_216 : Nat :=
  fastBlock! Q 23500 21 1 3 216 12 vQ13_228

private theorem pQ13_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 21 1 3 vQ13_228 = vQ13_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_216 : Nodes.pack (Q.drop 216) 23500 21 1 3 0 = vQ13_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ13_228 pQ13_216

private noncomputable def vQ13_204 : Nat :=
  fastBlock! Q 23500 21 1 3 204 12 vQ13_216

private theorem pQ13_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 21 1 3 vQ13_216 = vQ13_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_204 : Nodes.pack (Q.drop 204) 23500 21 1 3 0 = vQ13_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ13_216 pQ13_204

private noncomputable def vQ13_192 : Nat :=
  fastBlock! Q 23500 21 1 3 192 12 vQ13_204

private theorem pQ13_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 21 1 3 vQ13_204 = vQ13_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_192 : Nodes.pack (Q.drop 192) 23500 21 1 3 0 = vQ13_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ13_204 pQ13_192

private noncomputable def vQ13_180 : Nat :=
  fastBlock! Q 23500 21 1 3 180 12 vQ13_192

private theorem pQ13_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 21 1 3 vQ13_192 = vQ13_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_180 : Nodes.pack (Q.drop 180) 23500 21 1 3 0 = vQ13_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ13_192 pQ13_180

private noncomputable def vQ13_168 : Nat :=
  fastBlock! Q 23500 21 1 3 168 12 vQ13_180

private theorem pQ13_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 21 1 3 vQ13_180 = vQ13_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_168 : Nodes.pack (Q.drop 168) 23500 21 1 3 0 = vQ13_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ13_180 pQ13_168

private noncomputable def vQ13_156 : Nat :=
  fastBlock! Q 23500 21 1 3 156 12 vQ13_168

private theorem pQ13_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 21 1 3 vQ13_168 = vQ13_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_156 : Nodes.pack (Q.drop 156) 23500 21 1 3 0 = vQ13_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ13_168 pQ13_156

private noncomputable def vQ13_144 : Nat :=
  fastBlock! Q 23500 21 1 3 144 12 vQ13_156

private theorem pQ13_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 21 1 3 vQ13_156 = vQ13_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_144 : Nodes.pack (Q.drop 144) 23500 21 1 3 0 = vQ13_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ13_156 pQ13_144

private noncomputable def vQ13_132 : Nat :=
  fastBlock! Q 23500 21 1 3 132 12 vQ13_144

private theorem pQ13_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 21 1 3 vQ13_144 = vQ13_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_132 : Nodes.pack (Q.drop 132) 23500 21 1 3 0 = vQ13_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ13_144 pQ13_132

private noncomputable def vQ13_120 : Nat :=
  fastBlock! Q 23500 21 1 3 120 12 vQ13_132

private theorem pQ13_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 21 1 3 vQ13_132 = vQ13_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_120 : Nodes.pack (Q.drop 120) 23500 21 1 3 0 = vQ13_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ13_132 pQ13_120

private noncomputable def vQ13_108 : Nat :=
  fastBlock! Q 23500 21 1 3 108 12 vQ13_120

private theorem pQ13_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 21 1 3 vQ13_120 = vQ13_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_108 : Nodes.pack (Q.drop 108) 23500 21 1 3 0 = vQ13_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ13_120 pQ13_108

private noncomputable def vQ13_96 : Nat :=
  fastBlock! Q 23500 21 1 3 96 12 vQ13_108

private theorem pQ13_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 21 1 3 vQ13_108 = vQ13_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_96 : Nodes.pack (Q.drop 96) 23500 21 1 3 0 = vQ13_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ13_108 pQ13_96

private noncomputable def vQ13_84 : Nat :=
  fastBlock! Q 23500 21 1 3 84 12 vQ13_96

private theorem pQ13_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 21 1 3 vQ13_96 = vQ13_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_84 : Nodes.pack (Q.drop 84) 23500 21 1 3 0 = vQ13_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ13_96 pQ13_84

private noncomputable def vQ13_72 : Nat :=
  fastBlock! Q 23500 21 1 3 72 12 vQ13_84

private theorem pQ13_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 21 1 3 vQ13_84 = vQ13_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_72 : Nodes.pack (Q.drop 72) 23500 21 1 3 0 = vQ13_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ13_84 pQ13_72

private noncomputable def vQ13_60 : Nat :=
  fastBlock! Q 23500 21 1 3 60 12 vQ13_72

private theorem pQ13_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 21 1 3 vQ13_72 = vQ13_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_60 : Nodes.pack (Q.drop 60) 23500 21 1 3 0 = vQ13_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ13_72 pQ13_60

private noncomputable def vQ13_48 : Nat :=
  fastBlock! Q 23500 21 1 3 48 12 vQ13_60

private theorem pQ13_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 21 1 3 vQ13_60 = vQ13_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_48 : Nodes.pack (Q.drop 48) 23500 21 1 3 0 = vQ13_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ13_60 pQ13_48

private noncomputable def vQ13_36 : Nat :=
  fastBlock! Q 23500 21 1 3 36 12 vQ13_48

private theorem pQ13_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 21 1 3 vQ13_48 = vQ13_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_36 : Nodes.pack (Q.drop 36) 23500 21 1 3 0 = vQ13_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ13_48 pQ13_36

private noncomputable def vQ13_24 : Nat :=
  fastBlock! Q 23500 21 1 3 24 12 vQ13_36

private theorem pQ13_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 21 1 3 vQ13_36 = vQ13_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_24 : Nodes.pack (Q.drop 24) 23500 21 1 3 0 = vQ13_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ13_36 pQ13_24

private noncomputable def vQ13_12 : Nat :=
  fastBlock! Q 23500 21 1 3 12 12 vQ13_24

private theorem pQ13_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 21 1 3 vQ13_24 = vQ13_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_12 : Nodes.pack (Q.drop 12) 23500 21 1 3 0 = vQ13_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ13_24 pQ13_12

private noncomputable def vQ13_0 : Nat :=
  fastBlock! Q 23500 21 1 3 0 12 vQ13_12

private theorem pQ13_0 :
    Nodes.pack (Q.take 12) 23500 21 1 3 vQ13_12 = vQ13_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ13_0 : Nodes.pack Q 23500 21 1 3 0 = vQ13_0 :=
  Nodes.first (count := 12) qQ13_12 pQ13_0

theorem verifyB13 : Nodes.widePack P 23500 21 1 3 0 = Nodes.widePack Q 23500 21 1 3 0 := by
  exact (Nodes.widePack_eq P 23500 21 1 3 0).trans
    (qP13_0.trans ((show vP13_0 = vQ13_0 from rfl).trans
      (qQ13_0.symm.trans (Nodes.widePack_eq Q 23500 21 1 3 0).symm)))

private noncomputable def vP15_232 : Nat :=
  fastBlock! P 23500 26 1 5 232 1 0

private theorem qP15_232 : Nodes.pack (P.drop 232) 23500 26 1 5 0 = vP15_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP15_224 : Nat :=
  fastBlock! P 23500 26 1 5 224 8 vP15_232

private theorem pP15_224 :
    Nodes.pack ((P.drop 224).take 8) 23500 26 1 5 vP15_232 = vP15_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_224 : Nodes.pack (P.drop 224) 23500 26 1 5 0 = vP15_224 :=
  Nodes.suffix (start := 224) (count := 8) qP15_232 pP15_224

private noncomputable def vP15_216 : Nat :=
  fastBlock! P 23500 26 1 5 216 8 vP15_224

private theorem pP15_216 :
    Nodes.pack ((P.drop 216).take 8) 23500 26 1 5 vP15_224 = vP15_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_216 : Nodes.pack (P.drop 216) 23500 26 1 5 0 = vP15_216 :=
  Nodes.suffix (start := 216) (count := 8) qP15_224 pP15_216

private noncomputable def vP15_208 : Nat :=
  fastBlock! P 23500 26 1 5 208 8 vP15_216

private theorem pP15_208 :
    Nodes.pack ((P.drop 208).take 8) 23500 26 1 5 vP15_216 = vP15_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_208 : Nodes.pack (P.drop 208) 23500 26 1 5 0 = vP15_208 :=
  Nodes.suffix (start := 208) (count := 8) qP15_216 pP15_208

private noncomputable def vP15_200 : Nat :=
  fastBlock! P 23500 26 1 5 200 8 vP15_208

private theorem pP15_200 :
    Nodes.pack ((P.drop 200).take 8) 23500 26 1 5 vP15_208 = vP15_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_200 : Nodes.pack (P.drop 200) 23500 26 1 5 0 = vP15_200 :=
  Nodes.suffix (start := 200) (count := 8) qP15_208 pP15_200

private noncomputable def vP15_192 : Nat :=
  fastBlock! P 23500 26 1 5 192 8 vP15_200

private theorem pP15_192 :
    Nodes.pack ((P.drop 192).take 8) 23500 26 1 5 vP15_200 = vP15_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_192 : Nodes.pack (P.drop 192) 23500 26 1 5 0 = vP15_192 :=
  Nodes.suffix (start := 192) (count := 8) qP15_200 pP15_192

private noncomputable def vP15_184 : Nat :=
  fastBlock! P 23500 26 1 5 184 8 vP15_192

private theorem pP15_184 :
    Nodes.pack ((P.drop 184).take 8) 23500 26 1 5 vP15_192 = vP15_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_184 : Nodes.pack (P.drop 184) 23500 26 1 5 0 = vP15_184 :=
  Nodes.suffix (start := 184) (count := 8) qP15_192 pP15_184

private noncomputable def vP15_176 : Nat :=
  fastBlock! P 23500 26 1 5 176 8 vP15_184

private theorem pP15_176 :
    Nodes.pack ((P.drop 176).take 8) 23500 26 1 5 vP15_184 = vP15_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_176 : Nodes.pack (P.drop 176) 23500 26 1 5 0 = vP15_176 :=
  Nodes.suffix (start := 176) (count := 8) qP15_184 pP15_176

private noncomputable def vP15_168 : Nat :=
  fastBlock! P 23500 26 1 5 168 8 vP15_176

private theorem pP15_168 :
    Nodes.pack ((P.drop 168).take 8) 23500 26 1 5 vP15_176 = vP15_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_168 : Nodes.pack (P.drop 168) 23500 26 1 5 0 = vP15_168 :=
  Nodes.suffix (start := 168) (count := 8) qP15_176 pP15_168

private noncomputable def vP15_160 : Nat :=
  fastBlock! P 23500 26 1 5 160 8 vP15_168

private theorem pP15_160 :
    Nodes.pack ((P.drop 160).take 8) 23500 26 1 5 vP15_168 = vP15_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_160 : Nodes.pack (P.drop 160) 23500 26 1 5 0 = vP15_160 :=
  Nodes.suffix (start := 160) (count := 8) qP15_168 pP15_160

private noncomputable def vP15_152 : Nat :=
  fastBlock! P 23500 26 1 5 152 8 vP15_160

private theorem pP15_152 :
    Nodes.pack ((P.drop 152).take 8) 23500 26 1 5 vP15_160 = vP15_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_152 : Nodes.pack (P.drop 152) 23500 26 1 5 0 = vP15_152 :=
  Nodes.suffix (start := 152) (count := 8) qP15_160 pP15_152

private noncomputable def vP15_144 : Nat :=
  fastBlock! P 23500 26 1 5 144 8 vP15_152

private theorem pP15_144 :
    Nodes.pack ((P.drop 144).take 8) 23500 26 1 5 vP15_152 = vP15_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_144 : Nodes.pack (P.drop 144) 23500 26 1 5 0 = vP15_144 :=
  Nodes.suffix (start := 144) (count := 8) qP15_152 pP15_144

private noncomputable def vP15_136 : Nat :=
  fastBlock! P 23500 26 1 5 136 8 vP15_144

private theorem pP15_136 :
    Nodes.pack ((P.drop 136).take 8) 23500 26 1 5 vP15_144 = vP15_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_136 : Nodes.pack (P.drop 136) 23500 26 1 5 0 = vP15_136 :=
  Nodes.suffix (start := 136) (count := 8) qP15_144 pP15_136

private noncomputable def vP15_128 : Nat :=
  fastBlock! P 23500 26 1 5 128 8 vP15_136

private theorem pP15_128 :
    Nodes.pack ((P.drop 128).take 8) 23500 26 1 5 vP15_136 = vP15_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_128 : Nodes.pack (P.drop 128) 23500 26 1 5 0 = vP15_128 :=
  Nodes.suffix (start := 128) (count := 8) qP15_136 pP15_128

private noncomputable def vP15_120 : Nat :=
  fastBlock! P 23500 26 1 5 120 8 vP15_128

private theorem pP15_120 :
    Nodes.pack ((P.drop 120).take 8) 23500 26 1 5 vP15_128 = vP15_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_120 : Nodes.pack (P.drop 120) 23500 26 1 5 0 = vP15_120 :=
  Nodes.suffix (start := 120) (count := 8) qP15_128 pP15_120

private noncomputable def vP15_112 : Nat :=
  fastBlock! P 23500 26 1 5 112 8 vP15_120

private theorem pP15_112 :
    Nodes.pack ((P.drop 112).take 8) 23500 26 1 5 vP15_120 = vP15_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_112 : Nodes.pack (P.drop 112) 23500 26 1 5 0 = vP15_112 :=
  Nodes.suffix (start := 112) (count := 8) qP15_120 pP15_112

private noncomputable def vP15_104 : Nat :=
  fastBlock! P 23500 26 1 5 104 8 vP15_112

private theorem pP15_104 :
    Nodes.pack ((P.drop 104).take 8) 23500 26 1 5 vP15_112 = vP15_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_104 : Nodes.pack (P.drop 104) 23500 26 1 5 0 = vP15_104 :=
  Nodes.suffix (start := 104) (count := 8) qP15_112 pP15_104

private noncomputable def vP15_96 : Nat :=
  fastBlock! P 23500 26 1 5 96 8 vP15_104

private theorem pP15_96 :
    Nodes.pack ((P.drop 96).take 8) 23500 26 1 5 vP15_104 = vP15_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_96 : Nodes.pack (P.drop 96) 23500 26 1 5 0 = vP15_96 :=
  Nodes.suffix (start := 96) (count := 8) qP15_104 pP15_96

private noncomputable def vP15_88 : Nat :=
  fastBlock! P 23500 26 1 5 88 8 vP15_96

private theorem pP15_88 :
    Nodes.pack ((P.drop 88).take 8) 23500 26 1 5 vP15_96 = vP15_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_88 : Nodes.pack (P.drop 88) 23500 26 1 5 0 = vP15_88 :=
  Nodes.suffix (start := 88) (count := 8) qP15_96 pP15_88

private noncomputable def vP15_80 : Nat :=
  fastBlock! P 23500 26 1 5 80 8 vP15_88

private theorem pP15_80 :
    Nodes.pack ((P.drop 80).take 8) 23500 26 1 5 vP15_88 = vP15_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_80 : Nodes.pack (P.drop 80) 23500 26 1 5 0 = vP15_80 :=
  Nodes.suffix (start := 80) (count := 8) qP15_88 pP15_80

private noncomputable def vP15_72 : Nat :=
  fastBlock! P 23500 26 1 5 72 8 vP15_80

private theorem pP15_72 :
    Nodes.pack ((P.drop 72).take 8) 23500 26 1 5 vP15_80 = vP15_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_72 : Nodes.pack (P.drop 72) 23500 26 1 5 0 = vP15_72 :=
  Nodes.suffix (start := 72) (count := 8) qP15_80 pP15_72

private noncomputable def vP15_64 : Nat :=
  fastBlock! P 23500 26 1 5 64 8 vP15_72

private theorem pP15_64 :
    Nodes.pack ((P.drop 64).take 8) 23500 26 1 5 vP15_72 = vP15_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_64 : Nodes.pack (P.drop 64) 23500 26 1 5 0 = vP15_64 :=
  Nodes.suffix (start := 64) (count := 8) qP15_72 pP15_64

private noncomputable def vP15_56 : Nat :=
  fastBlock! P 23500 26 1 5 56 8 vP15_64

private theorem pP15_56 :
    Nodes.pack ((P.drop 56).take 8) 23500 26 1 5 vP15_64 = vP15_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_56 : Nodes.pack (P.drop 56) 23500 26 1 5 0 = vP15_56 :=
  Nodes.suffix (start := 56) (count := 8) qP15_64 pP15_56

private noncomputable def vP15_48 : Nat :=
  fastBlock! P 23500 26 1 5 48 8 vP15_56

private theorem pP15_48 :
    Nodes.pack ((P.drop 48).take 8) 23500 26 1 5 vP15_56 = vP15_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_48 : Nodes.pack (P.drop 48) 23500 26 1 5 0 = vP15_48 :=
  Nodes.suffix (start := 48) (count := 8) qP15_56 pP15_48

private noncomputable def vP15_40 : Nat :=
  fastBlock! P 23500 26 1 5 40 8 vP15_48

private theorem pP15_40 :
    Nodes.pack ((P.drop 40).take 8) 23500 26 1 5 vP15_48 = vP15_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_40 : Nodes.pack (P.drop 40) 23500 26 1 5 0 = vP15_40 :=
  Nodes.suffix (start := 40) (count := 8) qP15_48 pP15_40

private noncomputable def vP15_32 : Nat :=
  fastBlock! P 23500 26 1 5 32 8 vP15_40

private theorem pP15_32 :
    Nodes.pack ((P.drop 32).take 8) 23500 26 1 5 vP15_40 = vP15_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_32 : Nodes.pack (P.drop 32) 23500 26 1 5 0 = vP15_32 :=
  Nodes.suffix (start := 32) (count := 8) qP15_40 pP15_32

private noncomputable def vP15_24 : Nat :=
  fastBlock! P 23500 26 1 5 24 8 vP15_32

private theorem pP15_24 :
    Nodes.pack ((P.drop 24).take 8) 23500 26 1 5 vP15_32 = vP15_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_24 : Nodes.pack (P.drop 24) 23500 26 1 5 0 = vP15_24 :=
  Nodes.suffix (start := 24) (count := 8) qP15_32 pP15_24

private noncomputable def vP15_16 : Nat :=
  fastBlock! P 23500 26 1 5 16 8 vP15_24

private theorem pP15_16 :
    Nodes.pack ((P.drop 16).take 8) 23500 26 1 5 vP15_24 = vP15_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_16 : Nodes.pack (P.drop 16) 23500 26 1 5 0 = vP15_16 :=
  Nodes.suffix (start := 16) (count := 8) qP15_24 pP15_16

private noncomputable def vP15_8 : Nat :=
  fastBlock! P 23500 26 1 5 8 8 vP15_16

private theorem pP15_8 :
    Nodes.pack ((P.drop 8).take 8) 23500 26 1 5 vP15_16 = vP15_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_8 : Nodes.pack (P.drop 8) 23500 26 1 5 0 = vP15_8 :=
  Nodes.suffix (start := 8) (count := 8) qP15_16 pP15_8

private noncomputable def vP15_0 : Nat :=
  fastBlock! P 23500 26 1 5 0 8 vP15_8

private theorem pP15_0 :
    Nodes.pack (P.take 8) 23500 26 1 5 vP15_8 = vP15_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP15_0 : Nodes.pack P 23500 26 1 5 0 = vP15_0 :=
  Nodes.first (count := 8) qP15_8 pP15_0

private noncomputable def vQ15_232 : Nat :=
  fastBlock! Q 23500 26 1 5 232 1 0

private theorem qQ15_232 : Nodes.pack (Q.drop 232) 23500 26 1 5 0 = vQ15_232 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ15_224 : Nat :=
  fastBlock! Q 23500 26 1 5 224 8 vQ15_232

private theorem pQ15_224 :
    Nodes.pack ((Q.drop 224).take 8) 23500 26 1 5 vQ15_232 = vQ15_224 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_224 : Nodes.pack (Q.drop 224) 23500 26 1 5 0 = vQ15_224 :=
  Nodes.suffix (start := 224) (count := 8) qQ15_232 pQ15_224

private noncomputable def vQ15_216 : Nat :=
  fastBlock! Q 23500 26 1 5 216 8 vQ15_224

private theorem pQ15_216 :
    Nodes.pack ((Q.drop 216).take 8) 23500 26 1 5 vQ15_224 = vQ15_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_216 : Nodes.pack (Q.drop 216) 23500 26 1 5 0 = vQ15_216 :=
  Nodes.suffix (start := 216) (count := 8) qQ15_224 pQ15_216

private noncomputable def vQ15_208 : Nat :=
  fastBlock! Q 23500 26 1 5 208 8 vQ15_216

private theorem pQ15_208 :
    Nodes.pack ((Q.drop 208).take 8) 23500 26 1 5 vQ15_216 = vQ15_208 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_208 : Nodes.pack (Q.drop 208) 23500 26 1 5 0 = vQ15_208 :=
  Nodes.suffix (start := 208) (count := 8) qQ15_216 pQ15_208

private noncomputable def vQ15_200 : Nat :=
  fastBlock! Q 23500 26 1 5 200 8 vQ15_208

private theorem pQ15_200 :
    Nodes.pack ((Q.drop 200).take 8) 23500 26 1 5 vQ15_208 = vQ15_200 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_200 : Nodes.pack (Q.drop 200) 23500 26 1 5 0 = vQ15_200 :=
  Nodes.suffix (start := 200) (count := 8) qQ15_208 pQ15_200

private noncomputable def vQ15_192 : Nat :=
  fastBlock! Q 23500 26 1 5 192 8 vQ15_200

private theorem pQ15_192 :
    Nodes.pack ((Q.drop 192).take 8) 23500 26 1 5 vQ15_200 = vQ15_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_192 : Nodes.pack (Q.drop 192) 23500 26 1 5 0 = vQ15_192 :=
  Nodes.suffix (start := 192) (count := 8) qQ15_200 pQ15_192

private noncomputable def vQ15_184 : Nat :=
  fastBlock! Q 23500 26 1 5 184 8 vQ15_192

private theorem pQ15_184 :
    Nodes.pack ((Q.drop 184).take 8) 23500 26 1 5 vQ15_192 = vQ15_184 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_184 : Nodes.pack (Q.drop 184) 23500 26 1 5 0 = vQ15_184 :=
  Nodes.suffix (start := 184) (count := 8) qQ15_192 pQ15_184

private noncomputable def vQ15_176 : Nat :=
  fastBlock! Q 23500 26 1 5 176 8 vQ15_184

private theorem pQ15_176 :
    Nodes.pack ((Q.drop 176).take 8) 23500 26 1 5 vQ15_184 = vQ15_176 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_176 : Nodes.pack (Q.drop 176) 23500 26 1 5 0 = vQ15_176 :=
  Nodes.suffix (start := 176) (count := 8) qQ15_184 pQ15_176

private noncomputable def vQ15_168 : Nat :=
  fastBlock! Q 23500 26 1 5 168 8 vQ15_176

private theorem pQ15_168 :
    Nodes.pack ((Q.drop 168).take 8) 23500 26 1 5 vQ15_176 = vQ15_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_168 : Nodes.pack (Q.drop 168) 23500 26 1 5 0 = vQ15_168 :=
  Nodes.suffix (start := 168) (count := 8) qQ15_176 pQ15_168

private noncomputable def vQ15_160 : Nat :=
  fastBlock! Q 23500 26 1 5 160 8 vQ15_168

private theorem pQ15_160 :
    Nodes.pack ((Q.drop 160).take 8) 23500 26 1 5 vQ15_168 = vQ15_160 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_160 : Nodes.pack (Q.drop 160) 23500 26 1 5 0 = vQ15_160 :=
  Nodes.suffix (start := 160) (count := 8) qQ15_168 pQ15_160

private noncomputable def vQ15_152 : Nat :=
  fastBlock! Q 23500 26 1 5 152 8 vQ15_160

private theorem pQ15_152 :
    Nodes.pack ((Q.drop 152).take 8) 23500 26 1 5 vQ15_160 = vQ15_152 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_152 : Nodes.pack (Q.drop 152) 23500 26 1 5 0 = vQ15_152 :=
  Nodes.suffix (start := 152) (count := 8) qQ15_160 pQ15_152

private noncomputable def vQ15_144 : Nat :=
  fastBlock! Q 23500 26 1 5 144 8 vQ15_152

private theorem pQ15_144 :
    Nodes.pack ((Q.drop 144).take 8) 23500 26 1 5 vQ15_152 = vQ15_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_144 : Nodes.pack (Q.drop 144) 23500 26 1 5 0 = vQ15_144 :=
  Nodes.suffix (start := 144) (count := 8) qQ15_152 pQ15_144

private noncomputable def vQ15_136 : Nat :=
  fastBlock! Q 23500 26 1 5 136 8 vQ15_144

private theorem pQ15_136 :
    Nodes.pack ((Q.drop 136).take 8) 23500 26 1 5 vQ15_144 = vQ15_136 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_136 : Nodes.pack (Q.drop 136) 23500 26 1 5 0 = vQ15_136 :=
  Nodes.suffix (start := 136) (count := 8) qQ15_144 pQ15_136

private noncomputable def vQ15_128 : Nat :=
  fastBlock! Q 23500 26 1 5 128 8 vQ15_136

private theorem pQ15_128 :
    Nodes.pack ((Q.drop 128).take 8) 23500 26 1 5 vQ15_136 = vQ15_128 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_128 : Nodes.pack (Q.drop 128) 23500 26 1 5 0 = vQ15_128 :=
  Nodes.suffix (start := 128) (count := 8) qQ15_136 pQ15_128

private noncomputable def vQ15_120 : Nat :=
  fastBlock! Q 23500 26 1 5 120 8 vQ15_128

private theorem pQ15_120 :
    Nodes.pack ((Q.drop 120).take 8) 23500 26 1 5 vQ15_128 = vQ15_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_120 : Nodes.pack (Q.drop 120) 23500 26 1 5 0 = vQ15_120 :=
  Nodes.suffix (start := 120) (count := 8) qQ15_128 pQ15_120

private noncomputable def vQ15_112 : Nat :=
  fastBlock! Q 23500 26 1 5 112 8 vQ15_120

private theorem pQ15_112 :
    Nodes.pack ((Q.drop 112).take 8) 23500 26 1 5 vQ15_120 = vQ15_112 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_112 : Nodes.pack (Q.drop 112) 23500 26 1 5 0 = vQ15_112 :=
  Nodes.suffix (start := 112) (count := 8) qQ15_120 pQ15_112

private noncomputable def vQ15_104 : Nat :=
  fastBlock! Q 23500 26 1 5 104 8 vQ15_112

private theorem pQ15_104 :
    Nodes.pack ((Q.drop 104).take 8) 23500 26 1 5 vQ15_112 = vQ15_104 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_104 : Nodes.pack (Q.drop 104) 23500 26 1 5 0 = vQ15_104 :=
  Nodes.suffix (start := 104) (count := 8) qQ15_112 pQ15_104

private noncomputable def vQ15_96 : Nat :=
  fastBlock! Q 23500 26 1 5 96 8 vQ15_104

private theorem pQ15_96 :
    Nodes.pack ((Q.drop 96).take 8) 23500 26 1 5 vQ15_104 = vQ15_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_96 : Nodes.pack (Q.drop 96) 23500 26 1 5 0 = vQ15_96 :=
  Nodes.suffix (start := 96) (count := 8) qQ15_104 pQ15_96

private noncomputable def vQ15_88 : Nat :=
  fastBlock! Q 23500 26 1 5 88 8 vQ15_96

private theorem pQ15_88 :
    Nodes.pack ((Q.drop 88).take 8) 23500 26 1 5 vQ15_96 = vQ15_88 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_88 : Nodes.pack (Q.drop 88) 23500 26 1 5 0 = vQ15_88 :=
  Nodes.suffix (start := 88) (count := 8) qQ15_96 pQ15_88

private noncomputable def vQ15_80 : Nat :=
  fastBlock! Q 23500 26 1 5 80 8 vQ15_88

private theorem pQ15_80 :
    Nodes.pack ((Q.drop 80).take 8) 23500 26 1 5 vQ15_88 = vQ15_80 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_80 : Nodes.pack (Q.drop 80) 23500 26 1 5 0 = vQ15_80 :=
  Nodes.suffix (start := 80) (count := 8) qQ15_88 pQ15_80

private noncomputable def vQ15_72 : Nat :=
  fastBlock! Q 23500 26 1 5 72 8 vQ15_80

private theorem pQ15_72 :
    Nodes.pack ((Q.drop 72).take 8) 23500 26 1 5 vQ15_80 = vQ15_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_72 : Nodes.pack (Q.drop 72) 23500 26 1 5 0 = vQ15_72 :=
  Nodes.suffix (start := 72) (count := 8) qQ15_80 pQ15_72

private noncomputable def vQ15_64 : Nat :=
  fastBlock! Q 23500 26 1 5 64 8 vQ15_72

private theorem pQ15_64 :
    Nodes.pack ((Q.drop 64).take 8) 23500 26 1 5 vQ15_72 = vQ15_64 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_64 : Nodes.pack (Q.drop 64) 23500 26 1 5 0 = vQ15_64 :=
  Nodes.suffix (start := 64) (count := 8) qQ15_72 pQ15_64

private noncomputable def vQ15_56 : Nat :=
  fastBlock! Q 23500 26 1 5 56 8 vQ15_64

private theorem pQ15_56 :
    Nodes.pack ((Q.drop 56).take 8) 23500 26 1 5 vQ15_64 = vQ15_56 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_56 : Nodes.pack (Q.drop 56) 23500 26 1 5 0 = vQ15_56 :=
  Nodes.suffix (start := 56) (count := 8) qQ15_64 pQ15_56

private noncomputable def vQ15_48 : Nat :=
  fastBlock! Q 23500 26 1 5 48 8 vQ15_56

private theorem pQ15_48 :
    Nodes.pack ((Q.drop 48).take 8) 23500 26 1 5 vQ15_56 = vQ15_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_48 : Nodes.pack (Q.drop 48) 23500 26 1 5 0 = vQ15_48 :=
  Nodes.suffix (start := 48) (count := 8) qQ15_56 pQ15_48

private noncomputable def vQ15_40 : Nat :=
  fastBlock! Q 23500 26 1 5 40 8 vQ15_48

private theorem pQ15_40 :
    Nodes.pack ((Q.drop 40).take 8) 23500 26 1 5 vQ15_48 = vQ15_40 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_40 : Nodes.pack (Q.drop 40) 23500 26 1 5 0 = vQ15_40 :=
  Nodes.suffix (start := 40) (count := 8) qQ15_48 pQ15_40

private noncomputable def vQ15_32 : Nat :=
  fastBlock! Q 23500 26 1 5 32 8 vQ15_40

private theorem pQ15_32 :
    Nodes.pack ((Q.drop 32).take 8) 23500 26 1 5 vQ15_40 = vQ15_32 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_32 : Nodes.pack (Q.drop 32) 23500 26 1 5 0 = vQ15_32 :=
  Nodes.suffix (start := 32) (count := 8) qQ15_40 pQ15_32

private noncomputable def vQ15_24 : Nat :=
  fastBlock! Q 23500 26 1 5 24 8 vQ15_32

private theorem pQ15_24 :
    Nodes.pack ((Q.drop 24).take 8) 23500 26 1 5 vQ15_32 = vQ15_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_24 : Nodes.pack (Q.drop 24) 23500 26 1 5 0 = vQ15_24 :=
  Nodes.suffix (start := 24) (count := 8) qQ15_32 pQ15_24

private noncomputable def vQ15_16 : Nat :=
  fastBlock! Q 23500 26 1 5 16 8 vQ15_24

private theorem pQ15_16 :
    Nodes.pack ((Q.drop 16).take 8) 23500 26 1 5 vQ15_24 = vQ15_16 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_16 : Nodes.pack (Q.drop 16) 23500 26 1 5 0 = vQ15_16 :=
  Nodes.suffix (start := 16) (count := 8) qQ15_24 pQ15_16

private noncomputable def vQ15_8 : Nat :=
  fastBlock! Q 23500 26 1 5 8 8 vQ15_16

private theorem pQ15_8 :
    Nodes.pack ((Q.drop 8).take 8) 23500 26 1 5 vQ15_16 = vQ15_8 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_8 : Nodes.pack (Q.drop 8) 23500 26 1 5 0 = vQ15_8 :=
  Nodes.suffix (start := 8) (count := 8) qQ15_16 pQ15_8

private noncomputable def vQ15_0 : Nat :=
  fastBlock! Q 23500 26 1 5 0 8 vQ15_8

private theorem pQ15_0 :
    Nodes.pack (Q.take 8) 23500 26 1 5 vQ15_8 = vQ15_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ15_0 : Nodes.pack Q 23500 26 1 5 0 = vQ15_0 :=
  Nodes.first (count := 8) qQ15_8 pQ15_0

theorem verifyB15 : Nodes.widePack P 23500 26 1 5 0 = Nodes.widePack Q 23500 26 1 5 0 := by
  exact (Nodes.widePack_eq P 23500 26 1 5 0).trans
    (qP15_0.trans ((show vP15_0 = vQ15_0 from rfl).trans
      (qQ15_0.symm.trans (Nodes.widePack_eq Q 23500 26 1 5 0).symm)))

private noncomputable def vP16_228 : Nat :=
  fastBlock! P 23500 18 1 6 228 5 0

private theorem qP16_228 : Nodes.pack (P.drop 228) 23500 18 1 6 0 = vP16_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP16_216 : Nat :=
  fastBlock! P 23500 18 1 6 216 12 vP16_228

private theorem pP16_216 :
    Nodes.pack ((P.drop 216).take 12) 23500 18 1 6 vP16_228 = vP16_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_216 : Nodes.pack (P.drop 216) 23500 18 1 6 0 = vP16_216 :=
  Nodes.suffix (start := 216) (count := 12) qP16_228 pP16_216

private noncomputable def vP16_204 : Nat :=
  fastBlock! P 23500 18 1 6 204 12 vP16_216

private theorem pP16_204 :
    Nodes.pack ((P.drop 204).take 12) 23500 18 1 6 vP16_216 = vP16_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_204 : Nodes.pack (P.drop 204) 23500 18 1 6 0 = vP16_204 :=
  Nodes.suffix (start := 204) (count := 12) qP16_216 pP16_204

private noncomputable def vP16_192 : Nat :=
  fastBlock! P 23500 18 1 6 192 12 vP16_204

private theorem pP16_192 :
    Nodes.pack ((P.drop 192).take 12) 23500 18 1 6 vP16_204 = vP16_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_192 : Nodes.pack (P.drop 192) 23500 18 1 6 0 = vP16_192 :=
  Nodes.suffix (start := 192) (count := 12) qP16_204 pP16_192

private noncomputable def vP16_180 : Nat :=
  fastBlock! P 23500 18 1 6 180 12 vP16_192

private theorem pP16_180 :
    Nodes.pack ((P.drop 180).take 12) 23500 18 1 6 vP16_192 = vP16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_180 : Nodes.pack (P.drop 180) 23500 18 1 6 0 = vP16_180 :=
  Nodes.suffix (start := 180) (count := 12) qP16_192 pP16_180

private noncomputable def vP16_168 : Nat :=
  fastBlock! P 23500 18 1 6 168 12 vP16_180

private theorem pP16_168 :
    Nodes.pack ((P.drop 168).take 12) 23500 18 1 6 vP16_180 = vP16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_168 : Nodes.pack (P.drop 168) 23500 18 1 6 0 = vP16_168 :=
  Nodes.suffix (start := 168) (count := 12) qP16_180 pP16_168

private noncomputable def vP16_156 : Nat :=
  fastBlock! P 23500 18 1 6 156 12 vP16_168

private theorem pP16_156 :
    Nodes.pack ((P.drop 156).take 12) 23500 18 1 6 vP16_168 = vP16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_156 : Nodes.pack (P.drop 156) 23500 18 1 6 0 = vP16_156 :=
  Nodes.suffix (start := 156) (count := 12) qP16_168 pP16_156

private noncomputable def vP16_144 : Nat :=
  fastBlock! P 23500 18 1 6 144 12 vP16_156

private theorem pP16_144 :
    Nodes.pack ((P.drop 144).take 12) 23500 18 1 6 vP16_156 = vP16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_144 : Nodes.pack (P.drop 144) 23500 18 1 6 0 = vP16_144 :=
  Nodes.suffix (start := 144) (count := 12) qP16_156 pP16_144

private noncomputable def vP16_132 : Nat :=
  fastBlock! P 23500 18 1 6 132 12 vP16_144

private theorem pP16_132 :
    Nodes.pack ((P.drop 132).take 12) 23500 18 1 6 vP16_144 = vP16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_132 : Nodes.pack (P.drop 132) 23500 18 1 6 0 = vP16_132 :=
  Nodes.suffix (start := 132) (count := 12) qP16_144 pP16_132

private noncomputable def vP16_120 : Nat :=
  fastBlock! P 23500 18 1 6 120 12 vP16_132

private theorem pP16_120 :
    Nodes.pack ((P.drop 120).take 12) 23500 18 1 6 vP16_132 = vP16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_120 : Nodes.pack (P.drop 120) 23500 18 1 6 0 = vP16_120 :=
  Nodes.suffix (start := 120) (count := 12) qP16_132 pP16_120

private noncomputable def vP16_108 : Nat :=
  fastBlock! P 23500 18 1 6 108 12 vP16_120

private theorem pP16_108 :
    Nodes.pack ((P.drop 108).take 12) 23500 18 1 6 vP16_120 = vP16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_108 : Nodes.pack (P.drop 108) 23500 18 1 6 0 = vP16_108 :=
  Nodes.suffix (start := 108) (count := 12) qP16_120 pP16_108

private noncomputable def vP16_96 : Nat :=
  fastBlock! P 23500 18 1 6 96 12 vP16_108

private theorem pP16_96 :
    Nodes.pack ((P.drop 96).take 12) 23500 18 1 6 vP16_108 = vP16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_96 : Nodes.pack (P.drop 96) 23500 18 1 6 0 = vP16_96 :=
  Nodes.suffix (start := 96) (count := 12) qP16_108 pP16_96

private noncomputable def vP16_84 : Nat :=
  fastBlock! P 23500 18 1 6 84 12 vP16_96

private theorem pP16_84 :
    Nodes.pack ((P.drop 84).take 12) 23500 18 1 6 vP16_96 = vP16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_84 : Nodes.pack (P.drop 84) 23500 18 1 6 0 = vP16_84 :=
  Nodes.suffix (start := 84) (count := 12) qP16_96 pP16_84

private noncomputable def vP16_72 : Nat :=
  fastBlock! P 23500 18 1 6 72 12 vP16_84

private theorem pP16_72 :
    Nodes.pack ((P.drop 72).take 12) 23500 18 1 6 vP16_84 = vP16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_72 : Nodes.pack (P.drop 72) 23500 18 1 6 0 = vP16_72 :=
  Nodes.suffix (start := 72) (count := 12) qP16_84 pP16_72

private noncomputable def vP16_60 : Nat :=
  fastBlock! P 23500 18 1 6 60 12 vP16_72

private theorem pP16_60 :
    Nodes.pack ((P.drop 60).take 12) 23500 18 1 6 vP16_72 = vP16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_60 : Nodes.pack (P.drop 60) 23500 18 1 6 0 = vP16_60 :=
  Nodes.suffix (start := 60) (count := 12) qP16_72 pP16_60

private noncomputable def vP16_48 : Nat :=
  fastBlock! P 23500 18 1 6 48 12 vP16_60

private theorem pP16_48 :
    Nodes.pack ((P.drop 48).take 12) 23500 18 1 6 vP16_60 = vP16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_48 : Nodes.pack (P.drop 48) 23500 18 1 6 0 = vP16_48 :=
  Nodes.suffix (start := 48) (count := 12) qP16_60 pP16_48

private noncomputable def vP16_36 : Nat :=
  fastBlock! P 23500 18 1 6 36 12 vP16_48

private theorem pP16_36 :
    Nodes.pack ((P.drop 36).take 12) 23500 18 1 6 vP16_48 = vP16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_36 : Nodes.pack (P.drop 36) 23500 18 1 6 0 = vP16_36 :=
  Nodes.suffix (start := 36) (count := 12) qP16_48 pP16_36

private noncomputable def vP16_24 : Nat :=
  fastBlock! P 23500 18 1 6 24 12 vP16_36

private theorem pP16_24 :
    Nodes.pack ((P.drop 24).take 12) 23500 18 1 6 vP16_36 = vP16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_24 : Nodes.pack (P.drop 24) 23500 18 1 6 0 = vP16_24 :=
  Nodes.suffix (start := 24) (count := 12) qP16_36 pP16_24

private noncomputable def vP16_12 : Nat :=
  fastBlock! P 23500 18 1 6 12 12 vP16_24

private theorem pP16_12 :
    Nodes.pack ((P.drop 12).take 12) 23500 18 1 6 vP16_24 = vP16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_12 : Nodes.pack (P.drop 12) 23500 18 1 6 0 = vP16_12 :=
  Nodes.suffix (start := 12) (count := 12) qP16_24 pP16_12

private noncomputable def vP16_0 : Nat :=
  fastBlock! P 23500 18 1 6 0 12 vP16_12

private theorem pP16_0 :
    Nodes.pack (P.take 12) 23500 18 1 6 vP16_12 = vP16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_0 : Nodes.pack P 23500 18 1 6 0 = vP16_0 :=
  Nodes.first (count := 12) qP16_12 pP16_0

private noncomputable def vQ16_228 : Nat :=
  fastBlock! Q 23500 18 1 6 228 5 0

private theorem qQ16_228 : Nodes.pack (Q.drop 228) 23500 18 1 6 0 = vQ16_228 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ16_216 : Nat :=
  fastBlock! Q 23500 18 1 6 216 12 vQ16_228

private theorem pQ16_216 :
    Nodes.pack ((Q.drop 216).take 12) 23500 18 1 6 vQ16_228 = vQ16_216 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_216 : Nodes.pack (Q.drop 216) 23500 18 1 6 0 = vQ16_216 :=
  Nodes.suffix (start := 216) (count := 12) qQ16_228 pQ16_216

private noncomputable def vQ16_204 : Nat :=
  fastBlock! Q 23500 18 1 6 204 12 vQ16_216

private theorem pQ16_204 :
    Nodes.pack ((Q.drop 204).take 12) 23500 18 1 6 vQ16_216 = vQ16_204 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_204 : Nodes.pack (Q.drop 204) 23500 18 1 6 0 = vQ16_204 :=
  Nodes.suffix (start := 204) (count := 12) qQ16_216 pQ16_204

private noncomputable def vQ16_192 : Nat :=
  fastBlock! Q 23500 18 1 6 192 12 vQ16_204

private theorem pQ16_192 :
    Nodes.pack ((Q.drop 192).take 12) 23500 18 1 6 vQ16_204 = vQ16_192 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_192 : Nodes.pack (Q.drop 192) 23500 18 1 6 0 = vQ16_192 :=
  Nodes.suffix (start := 192) (count := 12) qQ16_204 pQ16_192

private noncomputable def vQ16_180 : Nat :=
  fastBlock! Q 23500 18 1 6 180 12 vQ16_192

private theorem pQ16_180 :
    Nodes.pack ((Q.drop 180).take 12) 23500 18 1 6 vQ16_192 = vQ16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_180 : Nodes.pack (Q.drop 180) 23500 18 1 6 0 = vQ16_180 :=
  Nodes.suffix (start := 180) (count := 12) qQ16_192 pQ16_180

private noncomputable def vQ16_168 : Nat :=
  fastBlock! Q 23500 18 1 6 168 12 vQ16_180

private theorem pQ16_168 :
    Nodes.pack ((Q.drop 168).take 12) 23500 18 1 6 vQ16_180 = vQ16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_168 : Nodes.pack (Q.drop 168) 23500 18 1 6 0 = vQ16_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ16_180 pQ16_168

private noncomputable def vQ16_156 : Nat :=
  fastBlock! Q 23500 18 1 6 156 12 vQ16_168

private theorem pQ16_156 :
    Nodes.pack ((Q.drop 156).take 12) 23500 18 1 6 vQ16_168 = vQ16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_156 : Nodes.pack (Q.drop 156) 23500 18 1 6 0 = vQ16_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ16_168 pQ16_156

private noncomputable def vQ16_144 : Nat :=
  fastBlock! Q 23500 18 1 6 144 12 vQ16_156

private theorem pQ16_144 :
    Nodes.pack ((Q.drop 144).take 12) 23500 18 1 6 vQ16_156 = vQ16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_144 : Nodes.pack (Q.drop 144) 23500 18 1 6 0 = vQ16_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ16_156 pQ16_144

private noncomputable def vQ16_132 : Nat :=
  fastBlock! Q 23500 18 1 6 132 12 vQ16_144

private theorem pQ16_132 :
    Nodes.pack ((Q.drop 132).take 12) 23500 18 1 6 vQ16_144 = vQ16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_132 : Nodes.pack (Q.drop 132) 23500 18 1 6 0 = vQ16_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ16_144 pQ16_132

private noncomputable def vQ16_120 : Nat :=
  fastBlock! Q 23500 18 1 6 120 12 vQ16_132

private theorem pQ16_120 :
    Nodes.pack ((Q.drop 120).take 12) 23500 18 1 6 vQ16_132 = vQ16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_120 : Nodes.pack (Q.drop 120) 23500 18 1 6 0 = vQ16_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ16_132 pQ16_120

private noncomputable def vQ16_108 : Nat :=
  fastBlock! Q 23500 18 1 6 108 12 vQ16_120

private theorem pQ16_108 :
    Nodes.pack ((Q.drop 108).take 12) 23500 18 1 6 vQ16_120 = vQ16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_108 : Nodes.pack (Q.drop 108) 23500 18 1 6 0 = vQ16_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ16_120 pQ16_108

private noncomputable def vQ16_96 : Nat :=
  fastBlock! Q 23500 18 1 6 96 12 vQ16_108

private theorem pQ16_96 :
    Nodes.pack ((Q.drop 96).take 12) 23500 18 1 6 vQ16_108 = vQ16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_96 : Nodes.pack (Q.drop 96) 23500 18 1 6 0 = vQ16_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ16_108 pQ16_96

private noncomputable def vQ16_84 : Nat :=
  fastBlock! Q 23500 18 1 6 84 12 vQ16_96

private theorem pQ16_84 :
    Nodes.pack ((Q.drop 84).take 12) 23500 18 1 6 vQ16_96 = vQ16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_84 : Nodes.pack (Q.drop 84) 23500 18 1 6 0 = vQ16_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ16_96 pQ16_84

private noncomputable def vQ16_72 : Nat :=
  fastBlock! Q 23500 18 1 6 72 12 vQ16_84

private theorem pQ16_72 :
    Nodes.pack ((Q.drop 72).take 12) 23500 18 1 6 vQ16_84 = vQ16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_72 : Nodes.pack (Q.drop 72) 23500 18 1 6 0 = vQ16_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ16_84 pQ16_72

private noncomputable def vQ16_60 : Nat :=
  fastBlock! Q 23500 18 1 6 60 12 vQ16_72

private theorem pQ16_60 :
    Nodes.pack ((Q.drop 60).take 12) 23500 18 1 6 vQ16_72 = vQ16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_60 : Nodes.pack (Q.drop 60) 23500 18 1 6 0 = vQ16_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ16_72 pQ16_60

private noncomputable def vQ16_48 : Nat :=
  fastBlock! Q 23500 18 1 6 48 12 vQ16_60

private theorem pQ16_48 :
    Nodes.pack ((Q.drop 48).take 12) 23500 18 1 6 vQ16_60 = vQ16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_48 : Nodes.pack (Q.drop 48) 23500 18 1 6 0 = vQ16_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ16_60 pQ16_48

private noncomputable def vQ16_36 : Nat :=
  fastBlock! Q 23500 18 1 6 36 12 vQ16_48

private theorem pQ16_36 :
    Nodes.pack ((Q.drop 36).take 12) 23500 18 1 6 vQ16_48 = vQ16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_36 : Nodes.pack (Q.drop 36) 23500 18 1 6 0 = vQ16_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ16_48 pQ16_36

private noncomputable def vQ16_24 : Nat :=
  fastBlock! Q 23500 18 1 6 24 12 vQ16_36

private theorem pQ16_24 :
    Nodes.pack ((Q.drop 24).take 12) 23500 18 1 6 vQ16_36 = vQ16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_24 : Nodes.pack (Q.drop 24) 23500 18 1 6 0 = vQ16_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ16_36 pQ16_24

private noncomputable def vQ16_12 : Nat :=
  fastBlock! Q 23500 18 1 6 12 12 vQ16_24

private theorem pQ16_12 :
    Nodes.pack ((Q.drop 12).take 12) 23500 18 1 6 vQ16_24 = vQ16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_12 : Nodes.pack (Q.drop 12) 23500 18 1 6 0 = vQ16_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ16_24 pQ16_12

private noncomputable def vQ16_0 : Nat :=
  fastBlock! Q 23500 18 1 6 0 12 vQ16_12

private theorem pQ16_0 :
    Nodes.pack (Q.take 12) 23500 18 1 6 vQ16_12 = vQ16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_0 : Nodes.pack Q 23500 18 1 6 0 = vQ16_0 :=
  Nodes.first (count := 12) qQ16_12 pQ16_0

theorem verifyB16 : Nodes.widePack P 23500 18 1 6 0 = Nodes.widePack Q 23500 18 1 6 0 := by
  exact (Nodes.widePack_eq P 23500 18 1 6 0).trans
    (qP16_0.trans ((show vP16_0 = vQ16_0 from rfl).trans
      (qQ16_0.symm.trans (Nodes.widePack_eq Q 23500 18 1 6 0).symm)))

end Erdos699.Peaks.Eight.Ord0143.P232
