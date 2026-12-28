module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Smaller Taylor checks for first coordinate 3, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP33_180 : Nat :=
  fastBlock! P 11946 16 3 3 180 9 0

private theorem qP33_180 : Nodes.pack (P.drop 180) 11946 16 3 3 0 = vP33_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP33_168 : Nat :=
  fastBlock! P 11946 16 3 3 168 12 vP33_180

private theorem pP33_168 :
    Nodes.pack ((P.drop 168).take 12) 11946 16 3 3 vP33_180 = vP33_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_168 : Nodes.pack (P.drop 168) 11946 16 3 3 0 = vP33_168 :=
  Nodes.suffix (start := 168) (count := 12) qP33_180 pP33_168

private noncomputable def vP33_156 : Nat :=
  fastBlock! P 11946 16 3 3 156 12 vP33_168

private theorem pP33_156 :
    Nodes.pack ((P.drop 156).take 12) 11946 16 3 3 vP33_168 = vP33_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_156 : Nodes.pack (P.drop 156) 11946 16 3 3 0 = vP33_156 :=
  Nodes.suffix (start := 156) (count := 12) qP33_168 pP33_156

private noncomputable def vP33_144 : Nat :=
  fastBlock! P 11946 16 3 3 144 12 vP33_156

private theorem pP33_144 :
    Nodes.pack ((P.drop 144).take 12) 11946 16 3 3 vP33_156 = vP33_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_144 : Nodes.pack (P.drop 144) 11946 16 3 3 0 = vP33_144 :=
  Nodes.suffix (start := 144) (count := 12) qP33_156 pP33_144

private noncomputable def vP33_132 : Nat :=
  fastBlock! P 11946 16 3 3 132 12 vP33_144

private theorem pP33_132 :
    Nodes.pack ((P.drop 132).take 12) 11946 16 3 3 vP33_144 = vP33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_132 : Nodes.pack (P.drop 132) 11946 16 3 3 0 = vP33_132 :=
  Nodes.suffix (start := 132) (count := 12) qP33_144 pP33_132

private noncomputable def vP33_120 : Nat :=
  fastBlock! P 11946 16 3 3 120 12 vP33_132

private theorem pP33_120 :
    Nodes.pack ((P.drop 120).take 12) 11946 16 3 3 vP33_132 = vP33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_120 : Nodes.pack (P.drop 120) 11946 16 3 3 0 = vP33_120 :=
  Nodes.suffix (start := 120) (count := 12) qP33_132 pP33_120

private noncomputable def vP33_108 : Nat :=
  fastBlock! P 11946 16 3 3 108 12 vP33_120

private theorem pP33_108 :
    Nodes.pack ((P.drop 108).take 12) 11946 16 3 3 vP33_120 = vP33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_108 : Nodes.pack (P.drop 108) 11946 16 3 3 0 = vP33_108 :=
  Nodes.suffix (start := 108) (count := 12) qP33_120 pP33_108

private noncomputable def vP33_96 : Nat :=
  fastBlock! P 11946 16 3 3 96 12 vP33_108

private theorem pP33_96 :
    Nodes.pack ((P.drop 96).take 12) 11946 16 3 3 vP33_108 = vP33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_96 : Nodes.pack (P.drop 96) 11946 16 3 3 0 = vP33_96 :=
  Nodes.suffix (start := 96) (count := 12) qP33_108 pP33_96

private noncomputable def vP33_84 : Nat :=
  fastBlock! P 11946 16 3 3 84 12 vP33_96

private theorem pP33_84 :
    Nodes.pack ((P.drop 84).take 12) 11946 16 3 3 vP33_96 = vP33_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_84 : Nodes.pack (P.drop 84) 11946 16 3 3 0 = vP33_84 :=
  Nodes.suffix (start := 84) (count := 12) qP33_96 pP33_84

private noncomputable def vP33_72 : Nat :=
  fastBlock! P 11946 16 3 3 72 12 vP33_84

private theorem pP33_72 :
    Nodes.pack ((P.drop 72).take 12) 11946 16 3 3 vP33_84 = vP33_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_72 : Nodes.pack (P.drop 72) 11946 16 3 3 0 = vP33_72 :=
  Nodes.suffix (start := 72) (count := 12) qP33_84 pP33_72

private noncomputable def vP33_60 : Nat :=
  fastBlock! P 11946 16 3 3 60 12 vP33_72

private theorem pP33_60 :
    Nodes.pack ((P.drop 60).take 12) 11946 16 3 3 vP33_72 = vP33_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_60 : Nodes.pack (P.drop 60) 11946 16 3 3 0 = vP33_60 :=
  Nodes.suffix (start := 60) (count := 12) qP33_72 pP33_60

private noncomputable def vP33_48 : Nat :=
  fastBlock! P 11946 16 3 3 48 12 vP33_60

private theorem pP33_48 :
    Nodes.pack ((P.drop 48).take 12) 11946 16 3 3 vP33_60 = vP33_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_48 : Nodes.pack (P.drop 48) 11946 16 3 3 0 = vP33_48 :=
  Nodes.suffix (start := 48) (count := 12) qP33_60 pP33_48

private noncomputable def vP33_36 : Nat :=
  fastBlock! P 11946 16 3 3 36 12 vP33_48

private theorem pP33_36 :
    Nodes.pack ((P.drop 36).take 12) 11946 16 3 3 vP33_48 = vP33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_36 : Nodes.pack (P.drop 36) 11946 16 3 3 0 = vP33_36 :=
  Nodes.suffix (start := 36) (count := 12) qP33_48 pP33_36

private noncomputable def vP33_24 : Nat :=
  fastBlock! P 11946 16 3 3 24 12 vP33_36

private theorem pP33_24 :
    Nodes.pack ((P.drop 24).take 12) 11946 16 3 3 vP33_36 = vP33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_24 : Nodes.pack (P.drop 24) 11946 16 3 3 0 = vP33_24 :=
  Nodes.suffix (start := 24) (count := 12) qP33_36 pP33_24

private noncomputable def vP33_12 : Nat :=
  fastBlock! P 11946 16 3 3 12 12 vP33_24

private theorem pP33_12 :
    Nodes.pack ((P.drop 12).take 12) 11946 16 3 3 vP33_24 = vP33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_12 : Nodes.pack (P.drop 12) 11946 16 3 3 0 = vP33_12 :=
  Nodes.suffix (start := 12) (count := 12) qP33_24 pP33_12

private noncomputable def vP33_0 : Nat :=
  fastBlock! P 11946 16 3 3 0 12 vP33_12

private theorem pP33_0 :
    Nodes.pack (P.take 12) 11946 16 3 3 vP33_12 = vP33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP33_0 : Nodes.pack P 11946 16 3 3 0 = vP33_0 :=
  Nodes.first (count := 12) qP33_12 pP33_0

private noncomputable def vQ33_180 : Nat :=
  fastBlock! Q 11946 16 3 3 180 9 0

private theorem qQ33_180 : Nodes.pack (Q.drop 180) 11946 16 3 3 0 = vQ33_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ33_168 : Nat :=
  fastBlock! Q 11946 16 3 3 168 12 vQ33_180

private theorem pQ33_168 :
    Nodes.pack ((Q.drop 168).take 12) 11946 16 3 3 vQ33_180 = vQ33_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_168 : Nodes.pack (Q.drop 168) 11946 16 3 3 0 = vQ33_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ33_180 pQ33_168

private noncomputable def vQ33_156 : Nat :=
  fastBlock! Q 11946 16 3 3 156 12 vQ33_168

private theorem pQ33_156 :
    Nodes.pack ((Q.drop 156).take 12) 11946 16 3 3 vQ33_168 = vQ33_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_156 : Nodes.pack (Q.drop 156) 11946 16 3 3 0 = vQ33_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ33_168 pQ33_156

private noncomputable def vQ33_144 : Nat :=
  fastBlock! Q 11946 16 3 3 144 12 vQ33_156

private theorem pQ33_144 :
    Nodes.pack ((Q.drop 144).take 12) 11946 16 3 3 vQ33_156 = vQ33_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_144 : Nodes.pack (Q.drop 144) 11946 16 3 3 0 = vQ33_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ33_156 pQ33_144

private noncomputable def vQ33_132 : Nat :=
  fastBlock! Q 11946 16 3 3 132 12 vQ33_144

private theorem pQ33_132 :
    Nodes.pack ((Q.drop 132).take 12) 11946 16 3 3 vQ33_144 = vQ33_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_132 : Nodes.pack (Q.drop 132) 11946 16 3 3 0 = vQ33_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ33_144 pQ33_132

private noncomputable def vQ33_120 : Nat :=
  fastBlock! Q 11946 16 3 3 120 12 vQ33_132

private theorem pQ33_120 :
    Nodes.pack ((Q.drop 120).take 12) 11946 16 3 3 vQ33_132 = vQ33_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_120 : Nodes.pack (Q.drop 120) 11946 16 3 3 0 = vQ33_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ33_132 pQ33_120

private noncomputable def vQ33_108 : Nat :=
  fastBlock! Q 11946 16 3 3 108 12 vQ33_120

private theorem pQ33_108 :
    Nodes.pack ((Q.drop 108).take 12) 11946 16 3 3 vQ33_120 = vQ33_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_108 : Nodes.pack (Q.drop 108) 11946 16 3 3 0 = vQ33_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ33_120 pQ33_108

private noncomputable def vQ33_96 : Nat :=
  fastBlock! Q 11946 16 3 3 96 12 vQ33_108

private theorem pQ33_96 :
    Nodes.pack ((Q.drop 96).take 12) 11946 16 3 3 vQ33_108 = vQ33_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_96 : Nodes.pack (Q.drop 96) 11946 16 3 3 0 = vQ33_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ33_108 pQ33_96

private noncomputable def vQ33_84 : Nat :=
  fastBlock! Q 11946 16 3 3 84 12 vQ33_96

private theorem pQ33_84 :
    Nodes.pack ((Q.drop 84).take 12) 11946 16 3 3 vQ33_96 = vQ33_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_84 : Nodes.pack (Q.drop 84) 11946 16 3 3 0 = vQ33_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ33_96 pQ33_84

private noncomputable def vQ33_72 : Nat :=
  fastBlock! Q 11946 16 3 3 72 12 vQ33_84

private theorem pQ33_72 :
    Nodes.pack ((Q.drop 72).take 12) 11946 16 3 3 vQ33_84 = vQ33_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_72 : Nodes.pack (Q.drop 72) 11946 16 3 3 0 = vQ33_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ33_84 pQ33_72

private noncomputable def vQ33_60 : Nat :=
  fastBlock! Q 11946 16 3 3 60 12 vQ33_72

private theorem pQ33_60 :
    Nodes.pack ((Q.drop 60).take 12) 11946 16 3 3 vQ33_72 = vQ33_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_60 : Nodes.pack (Q.drop 60) 11946 16 3 3 0 = vQ33_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ33_72 pQ33_60

private noncomputable def vQ33_48 : Nat :=
  fastBlock! Q 11946 16 3 3 48 12 vQ33_60

private theorem pQ33_48 :
    Nodes.pack ((Q.drop 48).take 12) 11946 16 3 3 vQ33_60 = vQ33_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_48 : Nodes.pack (Q.drop 48) 11946 16 3 3 0 = vQ33_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ33_60 pQ33_48

private noncomputable def vQ33_36 : Nat :=
  fastBlock! Q 11946 16 3 3 36 12 vQ33_48

private theorem pQ33_36 :
    Nodes.pack ((Q.drop 36).take 12) 11946 16 3 3 vQ33_48 = vQ33_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_36 : Nodes.pack (Q.drop 36) 11946 16 3 3 0 = vQ33_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ33_48 pQ33_36

private noncomputable def vQ33_24 : Nat :=
  fastBlock! Q 11946 16 3 3 24 12 vQ33_36

private theorem pQ33_24 :
    Nodes.pack ((Q.drop 24).take 12) 11946 16 3 3 vQ33_36 = vQ33_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_24 : Nodes.pack (Q.drop 24) 11946 16 3 3 0 = vQ33_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ33_36 pQ33_24

private noncomputable def vQ33_12 : Nat :=
  fastBlock! Q 11946 16 3 3 12 12 vQ33_24

private theorem pQ33_12 :
    Nodes.pack ((Q.drop 12).take 12) 11946 16 3 3 vQ33_24 = vQ33_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_12 : Nodes.pack (Q.drop 12) 11946 16 3 3 0 = vQ33_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ33_24 pQ33_12

private noncomputable def vQ33_0 : Nat :=
  fastBlock! Q 11946 16 3 3 0 12 vQ33_12

private theorem pQ33_0 :
    Nodes.pack (Q.take 12) 11946 16 3 3 vQ33_12 = vQ33_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ33_0 : Nodes.pack Q 11946 16 3 3 0 = vQ33_0 :=
  Nodes.first (count := 12) qQ33_12 pQ33_0

theorem verifyB33 : Nodes.widePack P 11946 16 3 3 0 = Nodes.widePack Q 11946 16 3 3 0 := by
  exact (Nodes.widePack_eq P 11946 16 3 3 0).trans
    (qP33_0.trans ((show vP33_0 = vQ33_0 from rfl).trans
      (qQ33_0.symm.trans (Nodes.widePack_eq Q 11946 16 3 3 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
