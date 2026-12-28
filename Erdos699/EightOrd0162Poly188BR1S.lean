module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Smaller Taylor checks for first coordinate 1, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP16_180 : Nat :=
  fastBlock! P 11946 8 1 6 180 9 0

private theorem qP16_180 : Nodes.pack (P.drop 180) 11946 8 1 6 0 = vP16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP16_168 : Nat :=
  fastBlock! P 11946 8 1 6 168 12 vP16_180

private theorem pP16_168 :
    Nodes.pack ((P.drop 168).take 12) 11946 8 1 6 vP16_180 = vP16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_168 : Nodes.pack (P.drop 168) 11946 8 1 6 0 = vP16_168 :=
  Nodes.suffix (start := 168) (count := 12) qP16_180 pP16_168

private noncomputable def vP16_156 : Nat :=
  fastBlock! P 11946 8 1 6 156 12 vP16_168

private theorem pP16_156 :
    Nodes.pack ((P.drop 156).take 12) 11946 8 1 6 vP16_168 = vP16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_156 : Nodes.pack (P.drop 156) 11946 8 1 6 0 = vP16_156 :=
  Nodes.suffix (start := 156) (count := 12) qP16_168 pP16_156

private noncomputable def vP16_144 : Nat :=
  fastBlock! P 11946 8 1 6 144 12 vP16_156

private theorem pP16_144 :
    Nodes.pack ((P.drop 144).take 12) 11946 8 1 6 vP16_156 = vP16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_144 : Nodes.pack (P.drop 144) 11946 8 1 6 0 = vP16_144 :=
  Nodes.suffix (start := 144) (count := 12) qP16_156 pP16_144

private noncomputable def vP16_132 : Nat :=
  fastBlock! P 11946 8 1 6 132 12 vP16_144

private theorem pP16_132 :
    Nodes.pack ((P.drop 132).take 12) 11946 8 1 6 vP16_144 = vP16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_132 : Nodes.pack (P.drop 132) 11946 8 1 6 0 = vP16_132 :=
  Nodes.suffix (start := 132) (count := 12) qP16_144 pP16_132

private noncomputable def vP16_120 : Nat :=
  fastBlock! P 11946 8 1 6 120 12 vP16_132

private theorem pP16_120 :
    Nodes.pack ((P.drop 120).take 12) 11946 8 1 6 vP16_132 = vP16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_120 : Nodes.pack (P.drop 120) 11946 8 1 6 0 = vP16_120 :=
  Nodes.suffix (start := 120) (count := 12) qP16_132 pP16_120

private noncomputable def vP16_108 : Nat :=
  fastBlock! P 11946 8 1 6 108 12 vP16_120

private theorem pP16_108 :
    Nodes.pack ((P.drop 108).take 12) 11946 8 1 6 vP16_120 = vP16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_108 : Nodes.pack (P.drop 108) 11946 8 1 6 0 = vP16_108 :=
  Nodes.suffix (start := 108) (count := 12) qP16_120 pP16_108

private noncomputable def vP16_96 : Nat :=
  fastBlock! P 11946 8 1 6 96 12 vP16_108

private theorem pP16_96 :
    Nodes.pack ((P.drop 96).take 12) 11946 8 1 6 vP16_108 = vP16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_96 : Nodes.pack (P.drop 96) 11946 8 1 6 0 = vP16_96 :=
  Nodes.suffix (start := 96) (count := 12) qP16_108 pP16_96

private noncomputable def vP16_84 : Nat :=
  fastBlock! P 11946 8 1 6 84 12 vP16_96

private theorem pP16_84 :
    Nodes.pack ((P.drop 84).take 12) 11946 8 1 6 vP16_96 = vP16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_84 : Nodes.pack (P.drop 84) 11946 8 1 6 0 = vP16_84 :=
  Nodes.suffix (start := 84) (count := 12) qP16_96 pP16_84

private noncomputable def vP16_72 : Nat :=
  fastBlock! P 11946 8 1 6 72 12 vP16_84

private theorem pP16_72 :
    Nodes.pack ((P.drop 72).take 12) 11946 8 1 6 vP16_84 = vP16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_72 : Nodes.pack (P.drop 72) 11946 8 1 6 0 = vP16_72 :=
  Nodes.suffix (start := 72) (count := 12) qP16_84 pP16_72

private noncomputable def vP16_60 : Nat :=
  fastBlock! P 11946 8 1 6 60 12 vP16_72

private theorem pP16_60 :
    Nodes.pack ((P.drop 60).take 12) 11946 8 1 6 vP16_72 = vP16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_60 : Nodes.pack (P.drop 60) 11946 8 1 6 0 = vP16_60 :=
  Nodes.suffix (start := 60) (count := 12) qP16_72 pP16_60

private noncomputable def vP16_48 : Nat :=
  fastBlock! P 11946 8 1 6 48 12 vP16_60

private theorem pP16_48 :
    Nodes.pack ((P.drop 48).take 12) 11946 8 1 6 vP16_60 = vP16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_48 : Nodes.pack (P.drop 48) 11946 8 1 6 0 = vP16_48 :=
  Nodes.suffix (start := 48) (count := 12) qP16_60 pP16_48

private noncomputable def vP16_36 : Nat :=
  fastBlock! P 11946 8 1 6 36 12 vP16_48

private theorem pP16_36 :
    Nodes.pack ((P.drop 36).take 12) 11946 8 1 6 vP16_48 = vP16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_36 : Nodes.pack (P.drop 36) 11946 8 1 6 0 = vP16_36 :=
  Nodes.suffix (start := 36) (count := 12) qP16_48 pP16_36

private noncomputable def vP16_24 : Nat :=
  fastBlock! P 11946 8 1 6 24 12 vP16_36

private theorem pP16_24 :
    Nodes.pack ((P.drop 24).take 12) 11946 8 1 6 vP16_36 = vP16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_24 : Nodes.pack (P.drop 24) 11946 8 1 6 0 = vP16_24 :=
  Nodes.suffix (start := 24) (count := 12) qP16_36 pP16_24

private noncomputable def vP16_12 : Nat :=
  fastBlock! P 11946 8 1 6 12 12 vP16_24

private theorem pP16_12 :
    Nodes.pack ((P.drop 12).take 12) 11946 8 1 6 vP16_24 = vP16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_12 : Nodes.pack (P.drop 12) 11946 8 1 6 0 = vP16_12 :=
  Nodes.suffix (start := 12) (count := 12) qP16_24 pP16_12

private noncomputable def vP16_0 : Nat :=
  fastBlock! P 11946 8 1 6 0 12 vP16_12

private theorem pP16_0 :
    Nodes.pack (P.take 12) 11946 8 1 6 vP16_12 = vP16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP16_0 : Nodes.pack P 11946 8 1 6 0 = vP16_0 :=
  Nodes.first (count := 12) qP16_12 pP16_0

private noncomputable def vQ16_180 : Nat :=
  fastBlock! Q 11946 8 1 6 180 9 0

private theorem qQ16_180 : Nodes.pack (Q.drop 180) 11946 8 1 6 0 = vQ16_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ16_168 : Nat :=
  fastBlock! Q 11946 8 1 6 168 12 vQ16_180

private theorem pQ16_168 :
    Nodes.pack ((Q.drop 168).take 12) 11946 8 1 6 vQ16_180 = vQ16_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_168 : Nodes.pack (Q.drop 168) 11946 8 1 6 0 = vQ16_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ16_180 pQ16_168

private noncomputable def vQ16_156 : Nat :=
  fastBlock! Q 11946 8 1 6 156 12 vQ16_168

private theorem pQ16_156 :
    Nodes.pack ((Q.drop 156).take 12) 11946 8 1 6 vQ16_168 = vQ16_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_156 : Nodes.pack (Q.drop 156) 11946 8 1 6 0 = vQ16_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ16_168 pQ16_156

private noncomputable def vQ16_144 : Nat :=
  fastBlock! Q 11946 8 1 6 144 12 vQ16_156

private theorem pQ16_144 :
    Nodes.pack ((Q.drop 144).take 12) 11946 8 1 6 vQ16_156 = vQ16_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_144 : Nodes.pack (Q.drop 144) 11946 8 1 6 0 = vQ16_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ16_156 pQ16_144

private noncomputable def vQ16_132 : Nat :=
  fastBlock! Q 11946 8 1 6 132 12 vQ16_144

private theorem pQ16_132 :
    Nodes.pack ((Q.drop 132).take 12) 11946 8 1 6 vQ16_144 = vQ16_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_132 : Nodes.pack (Q.drop 132) 11946 8 1 6 0 = vQ16_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ16_144 pQ16_132

private noncomputable def vQ16_120 : Nat :=
  fastBlock! Q 11946 8 1 6 120 12 vQ16_132

private theorem pQ16_120 :
    Nodes.pack ((Q.drop 120).take 12) 11946 8 1 6 vQ16_132 = vQ16_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_120 : Nodes.pack (Q.drop 120) 11946 8 1 6 0 = vQ16_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ16_132 pQ16_120

private noncomputable def vQ16_108 : Nat :=
  fastBlock! Q 11946 8 1 6 108 12 vQ16_120

private theorem pQ16_108 :
    Nodes.pack ((Q.drop 108).take 12) 11946 8 1 6 vQ16_120 = vQ16_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_108 : Nodes.pack (Q.drop 108) 11946 8 1 6 0 = vQ16_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ16_120 pQ16_108

private noncomputable def vQ16_96 : Nat :=
  fastBlock! Q 11946 8 1 6 96 12 vQ16_108

private theorem pQ16_96 :
    Nodes.pack ((Q.drop 96).take 12) 11946 8 1 6 vQ16_108 = vQ16_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_96 : Nodes.pack (Q.drop 96) 11946 8 1 6 0 = vQ16_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ16_108 pQ16_96

private noncomputable def vQ16_84 : Nat :=
  fastBlock! Q 11946 8 1 6 84 12 vQ16_96

private theorem pQ16_84 :
    Nodes.pack ((Q.drop 84).take 12) 11946 8 1 6 vQ16_96 = vQ16_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_84 : Nodes.pack (Q.drop 84) 11946 8 1 6 0 = vQ16_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ16_96 pQ16_84

private noncomputable def vQ16_72 : Nat :=
  fastBlock! Q 11946 8 1 6 72 12 vQ16_84

private theorem pQ16_72 :
    Nodes.pack ((Q.drop 72).take 12) 11946 8 1 6 vQ16_84 = vQ16_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_72 : Nodes.pack (Q.drop 72) 11946 8 1 6 0 = vQ16_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ16_84 pQ16_72

private noncomputable def vQ16_60 : Nat :=
  fastBlock! Q 11946 8 1 6 60 12 vQ16_72

private theorem pQ16_60 :
    Nodes.pack ((Q.drop 60).take 12) 11946 8 1 6 vQ16_72 = vQ16_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_60 : Nodes.pack (Q.drop 60) 11946 8 1 6 0 = vQ16_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ16_72 pQ16_60

private noncomputable def vQ16_48 : Nat :=
  fastBlock! Q 11946 8 1 6 48 12 vQ16_60

private theorem pQ16_48 :
    Nodes.pack ((Q.drop 48).take 12) 11946 8 1 6 vQ16_60 = vQ16_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_48 : Nodes.pack (Q.drop 48) 11946 8 1 6 0 = vQ16_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ16_60 pQ16_48

private noncomputable def vQ16_36 : Nat :=
  fastBlock! Q 11946 8 1 6 36 12 vQ16_48

private theorem pQ16_36 :
    Nodes.pack ((Q.drop 36).take 12) 11946 8 1 6 vQ16_48 = vQ16_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_36 : Nodes.pack (Q.drop 36) 11946 8 1 6 0 = vQ16_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ16_48 pQ16_36

private noncomputable def vQ16_24 : Nat :=
  fastBlock! Q 11946 8 1 6 24 12 vQ16_36

private theorem pQ16_24 :
    Nodes.pack ((Q.drop 24).take 12) 11946 8 1 6 vQ16_36 = vQ16_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_24 : Nodes.pack (Q.drop 24) 11946 8 1 6 0 = vQ16_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ16_36 pQ16_24

private noncomputable def vQ16_12 : Nat :=
  fastBlock! Q 11946 8 1 6 12 12 vQ16_24

private theorem pQ16_12 :
    Nodes.pack ((Q.drop 12).take 12) 11946 8 1 6 vQ16_24 = vQ16_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_12 : Nodes.pack (Q.drop 12) 11946 8 1 6 0 = vQ16_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ16_24 pQ16_12

private noncomputable def vQ16_0 : Nat :=
  fastBlock! Q 11946 8 1 6 0 12 vQ16_12

private theorem pQ16_0 :
    Nodes.pack (Q.take 12) 11946 8 1 6 vQ16_12 = vQ16_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ16_0 : Nodes.pack Q 11946 8 1 6 0 = vQ16_0 :=
  Nodes.first (count := 12) qQ16_12 pQ16_0

theorem verifyB16 : Nodes.widePack P 11946 8 1 6 0 = Nodes.widePack Q 11946 8 1 6 0 := by
  exact (Nodes.widePack_eq P 11946 8 1 6 0).trans
    (qP16_0.trans ((show vP16_0 = vQ16_0 from rfl).trans
      (qQ16_0.symm.trans (Nodes.widePack_eq Q 11946 8 1 6 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
