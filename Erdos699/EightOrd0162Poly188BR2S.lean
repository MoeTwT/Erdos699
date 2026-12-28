module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Smaller Taylor checks for first coordinate 2, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP24_180 : Nat :=
  fastBlock! P 11946 20 2 4 180 9 0

private theorem qP24_180 : Nodes.pack (P.drop 180) 11946 20 2 4 0 = vP24_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP24_168 : Nat :=
  fastBlock! P 11946 20 2 4 168 12 vP24_180

private theorem pP24_168 :
    Nodes.pack ((P.drop 168).take 12) 11946 20 2 4 vP24_180 = vP24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_168 : Nodes.pack (P.drop 168) 11946 20 2 4 0 = vP24_168 :=
  Nodes.suffix (start := 168) (count := 12) qP24_180 pP24_168

private noncomputable def vP24_156 : Nat :=
  fastBlock! P 11946 20 2 4 156 12 vP24_168

private theorem pP24_156 :
    Nodes.pack ((P.drop 156).take 12) 11946 20 2 4 vP24_168 = vP24_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_156 : Nodes.pack (P.drop 156) 11946 20 2 4 0 = vP24_156 :=
  Nodes.suffix (start := 156) (count := 12) qP24_168 pP24_156

private noncomputable def vP24_144 : Nat :=
  fastBlock! P 11946 20 2 4 144 12 vP24_156

private theorem pP24_144 :
    Nodes.pack ((P.drop 144).take 12) 11946 20 2 4 vP24_156 = vP24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_144 : Nodes.pack (P.drop 144) 11946 20 2 4 0 = vP24_144 :=
  Nodes.suffix (start := 144) (count := 12) qP24_156 pP24_144

private noncomputable def vP24_132 : Nat :=
  fastBlock! P 11946 20 2 4 132 12 vP24_144

private theorem pP24_132 :
    Nodes.pack ((P.drop 132).take 12) 11946 20 2 4 vP24_144 = vP24_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_132 : Nodes.pack (P.drop 132) 11946 20 2 4 0 = vP24_132 :=
  Nodes.suffix (start := 132) (count := 12) qP24_144 pP24_132

private noncomputable def vP24_120 : Nat :=
  fastBlock! P 11946 20 2 4 120 12 vP24_132

private theorem pP24_120 :
    Nodes.pack ((P.drop 120).take 12) 11946 20 2 4 vP24_132 = vP24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_120 : Nodes.pack (P.drop 120) 11946 20 2 4 0 = vP24_120 :=
  Nodes.suffix (start := 120) (count := 12) qP24_132 pP24_120

private noncomputable def vP24_108 : Nat :=
  fastBlock! P 11946 20 2 4 108 12 vP24_120

private theorem pP24_108 :
    Nodes.pack ((P.drop 108).take 12) 11946 20 2 4 vP24_120 = vP24_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_108 : Nodes.pack (P.drop 108) 11946 20 2 4 0 = vP24_108 :=
  Nodes.suffix (start := 108) (count := 12) qP24_120 pP24_108

private noncomputable def vP24_96 : Nat :=
  fastBlock! P 11946 20 2 4 96 12 vP24_108

private theorem pP24_96 :
    Nodes.pack ((P.drop 96).take 12) 11946 20 2 4 vP24_108 = vP24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_96 : Nodes.pack (P.drop 96) 11946 20 2 4 0 = vP24_96 :=
  Nodes.suffix (start := 96) (count := 12) qP24_108 pP24_96

private noncomputable def vP24_84 : Nat :=
  fastBlock! P 11946 20 2 4 84 12 vP24_96

private theorem pP24_84 :
    Nodes.pack ((P.drop 84).take 12) 11946 20 2 4 vP24_96 = vP24_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_84 : Nodes.pack (P.drop 84) 11946 20 2 4 0 = vP24_84 :=
  Nodes.suffix (start := 84) (count := 12) qP24_96 pP24_84

private noncomputable def vP24_72 : Nat :=
  fastBlock! P 11946 20 2 4 72 12 vP24_84

private theorem pP24_72 :
    Nodes.pack ((P.drop 72).take 12) 11946 20 2 4 vP24_84 = vP24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_72 : Nodes.pack (P.drop 72) 11946 20 2 4 0 = vP24_72 :=
  Nodes.suffix (start := 72) (count := 12) qP24_84 pP24_72

private noncomputable def vP24_60 : Nat :=
  fastBlock! P 11946 20 2 4 60 12 vP24_72

private theorem pP24_60 :
    Nodes.pack ((P.drop 60).take 12) 11946 20 2 4 vP24_72 = vP24_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_60 : Nodes.pack (P.drop 60) 11946 20 2 4 0 = vP24_60 :=
  Nodes.suffix (start := 60) (count := 12) qP24_72 pP24_60

private noncomputable def vP24_48 : Nat :=
  fastBlock! P 11946 20 2 4 48 12 vP24_60

private theorem pP24_48 :
    Nodes.pack ((P.drop 48).take 12) 11946 20 2 4 vP24_60 = vP24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_48 : Nodes.pack (P.drop 48) 11946 20 2 4 0 = vP24_48 :=
  Nodes.suffix (start := 48) (count := 12) qP24_60 pP24_48

private noncomputable def vP24_36 : Nat :=
  fastBlock! P 11946 20 2 4 36 12 vP24_48

private theorem pP24_36 :
    Nodes.pack ((P.drop 36).take 12) 11946 20 2 4 vP24_48 = vP24_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_36 : Nodes.pack (P.drop 36) 11946 20 2 4 0 = vP24_36 :=
  Nodes.suffix (start := 36) (count := 12) qP24_48 pP24_36

private noncomputable def vP24_24 : Nat :=
  fastBlock! P 11946 20 2 4 24 12 vP24_36

private theorem pP24_24 :
    Nodes.pack ((P.drop 24).take 12) 11946 20 2 4 vP24_36 = vP24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_24 : Nodes.pack (P.drop 24) 11946 20 2 4 0 = vP24_24 :=
  Nodes.suffix (start := 24) (count := 12) qP24_36 pP24_24

private noncomputable def vP24_12 : Nat :=
  fastBlock! P 11946 20 2 4 12 12 vP24_24

private theorem pP24_12 :
    Nodes.pack ((P.drop 12).take 12) 11946 20 2 4 vP24_24 = vP24_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_12 : Nodes.pack (P.drop 12) 11946 20 2 4 0 = vP24_12 :=
  Nodes.suffix (start := 12) (count := 12) qP24_24 pP24_12

private noncomputable def vP24_0 : Nat :=
  fastBlock! P 11946 20 2 4 0 12 vP24_12

private theorem pP24_0 :
    Nodes.pack (P.take 12) 11946 20 2 4 vP24_12 = vP24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP24_0 : Nodes.pack P 11946 20 2 4 0 = vP24_0 :=
  Nodes.first (count := 12) qP24_12 pP24_0

private noncomputable def vQ24_180 : Nat :=
  fastBlock! Q 11946 20 2 4 180 9 0

private theorem qQ24_180 : Nodes.pack (Q.drop 180) 11946 20 2 4 0 = vQ24_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ24_168 : Nat :=
  fastBlock! Q 11946 20 2 4 168 12 vQ24_180

private theorem pQ24_168 :
    Nodes.pack ((Q.drop 168).take 12) 11946 20 2 4 vQ24_180 = vQ24_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_168 : Nodes.pack (Q.drop 168) 11946 20 2 4 0 = vQ24_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ24_180 pQ24_168

private noncomputable def vQ24_156 : Nat :=
  fastBlock! Q 11946 20 2 4 156 12 vQ24_168

private theorem pQ24_156 :
    Nodes.pack ((Q.drop 156).take 12) 11946 20 2 4 vQ24_168 = vQ24_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_156 : Nodes.pack (Q.drop 156) 11946 20 2 4 0 = vQ24_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ24_168 pQ24_156

private noncomputable def vQ24_144 : Nat :=
  fastBlock! Q 11946 20 2 4 144 12 vQ24_156

private theorem pQ24_144 :
    Nodes.pack ((Q.drop 144).take 12) 11946 20 2 4 vQ24_156 = vQ24_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_144 : Nodes.pack (Q.drop 144) 11946 20 2 4 0 = vQ24_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ24_156 pQ24_144

private noncomputable def vQ24_132 : Nat :=
  fastBlock! Q 11946 20 2 4 132 12 vQ24_144

private theorem pQ24_132 :
    Nodes.pack ((Q.drop 132).take 12) 11946 20 2 4 vQ24_144 = vQ24_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_132 : Nodes.pack (Q.drop 132) 11946 20 2 4 0 = vQ24_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ24_144 pQ24_132

private noncomputable def vQ24_120 : Nat :=
  fastBlock! Q 11946 20 2 4 120 12 vQ24_132

private theorem pQ24_120 :
    Nodes.pack ((Q.drop 120).take 12) 11946 20 2 4 vQ24_132 = vQ24_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_120 : Nodes.pack (Q.drop 120) 11946 20 2 4 0 = vQ24_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ24_132 pQ24_120

private noncomputable def vQ24_108 : Nat :=
  fastBlock! Q 11946 20 2 4 108 12 vQ24_120

private theorem pQ24_108 :
    Nodes.pack ((Q.drop 108).take 12) 11946 20 2 4 vQ24_120 = vQ24_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_108 : Nodes.pack (Q.drop 108) 11946 20 2 4 0 = vQ24_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ24_120 pQ24_108

private noncomputable def vQ24_96 : Nat :=
  fastBlock! Q 11946 20 2 4 96 12 vQ24_108

private theorem pQ24_96 :
    Nodes.pack ((Q.drop 96).take 12) 11946 20 2 4 vQ24_108 = vQ24_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_96 : Nodes.pack (Q.drop 96) 11946 20 2 4 0 = vQ24_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ24_108 pQ24_96

private noncomputable def vQ24_84 : Nat :=
  fastBlock! Q 11946 20 2 4 84 12 vQ24_96

private theorem pQ24_84 :
    Nodes.pack ((Q.drop 84).take 12) 11946 20 2 4 vQ24_96 = vQ24_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_84 : Nodes.pack (Q.drop 84) 11946 20 2 4 0 = vQ24_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ24_96 pQ24_84

private noncomputable def vQ24_72 : Nat :=
  fastBlock! Q 11946 20 2 4 72 12 vQ24_84

private theorem pQ24_72 :
    Nodes.pack ((Q.drop 72).take 12) 11946 20 2 4 vQ24_84 = vQ24_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_72 : Nodes.pack (Q.drop 72) 11946 20 2 4 0 = vQ24_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ24_84 pQ24_72

private noncomputable def vQ24_60 : Nat :=
  fastBlock! Q 11946 20 2 4 60 12 vQ24_72

private theorem pQ24_60 :
    Nodes.pack ((Q.drop 60).take 12) 11946 20 2 4 vQ24_72 = vQ24_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_60 : Nodes.pack (Q.drop 60) 11946 20 2 4 0 = vQ24_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ24_72 pQ24_60

private noncomputable def vQ24_48 : Nat :=
  fastBlock! Q 11946 20 2 4 48 12 vQ24_60

private theorem pQ24_48 :
    Nodes.pack ((Q.drop 48).take 12) 11946 20 2 4 vQ24_60 = vQ24_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_48 : Nodes.pack (Q.drop 48) 11946 20 2 4 0 = vQ24_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ24_60 pQ24_48

private noncomputable def vQ24_36 : Nat :=
  fastBlock! Q 11946 20 2 4 36 12 vQ24_48

private theorem pQ24_36 :
    Nodes.pack ((Q.drop 36).take 12) 11946 20 2 4 vQ24_48 = vQ24_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_36 : Nodes.pack (Q.drop 36) 11946 20 2 4 0 = vQ24_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ24_48 pQ24_36

private noncomputable def vQ24_24 : Nat :=
  fastBlock! Q 11946 20 2 4 24 12 vQ24_36

private theorem pQ24_24 :
    Nodes.pack ((Q.drop 24).take 12) 11946 20 2 4 vQ24_36 = vQ24_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_24 : Nodes.pack (Q.drop 24) 11946 20 2 4 0 = vQ24_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ24_36 pQ24_24

private noncomputable def vQ24_12 : Nat :=
  fastBlock! Q 11946 20 2 4 12 12 vQ24_24

private theorem pQ24_12 :
    Nodes.pack ((Q.drop 12).take 12) 11946 20 2 4 vQ24_24 = vQ24_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_12 : Nodes.pack (Q.drop 12) 11946 20 2 4 0 = vQ24_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ24_24 pQ24_12

private noncomputable def vQ24_0 : Nat :=
  fastBlock! Q 11946 20 2 4 0 12 vQ24_12

private theorem pQ24_0 :
    Nodes.pack (Q.take 12) 11946 20 2 4 vQ24_12 = vQ24_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ24_0 : Nodes.pack Q 11946 20 2 4 0 = vQ24_0 :=
  Nodes.first (count := 12) qQ24_12 pQ24_0

theorem verifyB24 : Nodes.widePack P 11946 20 2 4 0 = Nodes.widePack Q 11946 20 2 4 0 := by
  exact (Nodes.widePack_eq P 11946 20 2 4 0).trans
    (qP24_0.trans ((show vP24_0 = vQ24_0 from rfl).trans
      (qQ24_0.symm.trans (Nodes.widePack_eq Q 11946 20 2 4 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
