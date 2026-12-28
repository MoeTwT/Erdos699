module

public import Erdos699.EightOrd0162Poly188BData

/-!
# Smaller Taylor checks for first coordinate 0, form B
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP02_180 : Nat :=
  fastBlock! P 11946 20 0 2 180 9 0

private theorem qP02_180 : Nodes.pack (P.drop 180) 11946 20 0 2 0 = vP02_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP02_168 : Nat :=
  fastBlock! P 11946 20 0 2 168 12 vP02_180

private theorem pP02_168 :
    Nodes.pack ((P.drop 168).take 12) 11946 20 0 2 vP02_180 = vP02_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_168 : Nodes.pack (P.drop 168) 11946 20 0 2 0 = vP02_168 :=
  Nodes.suffix (start := 168) (count := 12) qP02_180 pP02_168

private noncomputable def vP02_156 : Nat :=
  fastBlock! P 11946 20 0 2 156 12 vP02_168

private theorem pP02_156 :
    Nodes.pack ((P.drop 156).take 12) 11946 20 0 2 vP02_168 = vP02_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_156 : Nodes.pack (P.drop 156) 11946 20 0 2 0 = vP02_156 :=
  Nodes.suffix (start := 156) (count := 12) qP02_168 pP02_156

private noncomputable def vP02_144 : Nat :=
  fastBlock! P 11946 20 0 2 144 12 vP02_156

private theorem pP02_144 :
    Nodes.pack ((P.drop 144).take 12) 11946 20 0 2 vP02_156 = vP02_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_144 : Nodes.pack (P.drop 144) 11946 20 0 2 0 = vP02_144 :=
  Nodes.suffix (start := 144) (count := 12) qP02_156 pP02_144

private noncomputable def vP02_132 : Nat :=
  fastBlock! P 11946 20 0 2 132 12 vP02_144

private theorem pP02_132 :
    Nodes.pack ((P.drop 132).take 12) 11946 20 0 2 vP02_144 = vP02_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_132 : Nodes.pack (P.drop 132) 11946 20 0 2 0 = vP02_132 :=
  Nodes.suffix (start := 132) (count := 12) qP02_144 pP02_132

private noncomputable def vP02_120 : Nat :=
  fastBlock! P 11946 20 0 2 120 12 vP02_132

private theorem pP02_120 :
    Nodes.pack ((P.drop 120).take 12) 11946 20 0 2 vP02_132 = vP02_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_120 : Nodes.pack (P.drop 120) 11946 20 0 2 0 = vP02_120 :=
  Nodes.suffix (start := 120) (count := 12) qP02_132 pP02_120

private noncomputable def vP02_108 : Nat :=
  fastBlock! P 11946 20 0 2 108 12 vP02_120

private theorem pP02_108 :
    Nodes.pack ((P.drop 108).take 12) 11946 20 0 2 vP02_120 = vP02_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_108 : Nodes.pack (P.drop 108) 11946 20 0 2 0 = vP02_108 :=
  Nodes.suffix (start := 108) (count := 12) qP02_120 pP02_108

private noncomputable def vP02_96 : Nat :=
  fastBlock! P 11946 20 0 2 96 12 vP02_108

private theorem pP02_96 :
    Nodes.pack ((P.drop 96).take 12) 11946 20 0 2 vP02_108 = vP02_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_96 : Nodes.pack (P.drop 96) 11946 20 0 2 0 = vP02_96 :=
  Nodes.suffix (start := 96) (count := 12) qP02_108 pP02_96

private noncomputable def vP02_84 : Nat :=
  fastBlock! P 11946 20 0 2 84 12 vP02_96

private theorem pP02_84 :
    Nodes.pack ((P.drop 84).take 12) 11946 20 0 2 vP02_96 = vP02_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_84 : Nodes.pack (P.drop 84) 11946 20 0 2 0 = vP02_84 :=
  Nodes.suffix (start := 84) (count := 12) qP02_96 pP02_84

private noncomputable def vP02_72 : Nat :=
  fastBlock! P 11946 20 0 2 72 12 vP02_84

private theorem pP02_72 :
    Nodes.pack ((P.drop 72).take 12) 11946 20 0 2 vP02_84 = vP02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_72 : Nodes.pack (P.drop 72) 11946 20 0 2 0 = vP02_72 :=
  Nodes.suffix (start := 72) (count := 12) qP02_84 pP02_72

private noncomputable def vP02_60 : Nat :=
  fastBlock! P 11946 20 0 2 60 12 vP02_72

private theorem pP02_60 :
    Nodes.pack ((P.drop 60).take 12) 11946 20 0 2 vP02_72 = vP02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_60 : Nodes.pack (P.drop 60) 11946 20 0 2 0 = vP02_60 :=
  Nodes.suffix (start := 60) (count := 12) qP02_72 pP02_60

private noncomputable def vP02_48 : Nat :=
  fastBlock! P 11946 20 0 2 48 12 vP02_60

private theorem pP02_48 :
    Nodes.pack ((P.drop 48).take 12) 11946 20 0 2 vP02_60 = vP02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_48 : Nodes.pack (P.drop 48) 11946 20 0 2 0 = vP02_48 :=
  Nodes.suffix (start := 48) (count := 12) qP02_60 pP02_48

private noncomputable def vP02_36 : Nat :=
  fastBlock! P 11946 20 0 2 36 12 vP02_48

private theorem pP02_36 :
    Nodes.pack ((P.drop 36).take 12) 11946 20 0 2 vP02_48 = vP02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_36 : Nodes.pack (P.drop 36) 11946 20 0 2 0 = vP02_36 :=
  Nodes.suffix (start := 36) (count := 12) qP02_48 pP02_36

private noncomputable def vP02_24 : Nat :=
  fastBlock! P 11946 20 0 2 24 12 vP02_36

private theorem pP02_24 :
    Nodes.pack ((P.drop 24).take 12) 11946 20 0 2 vP02_36 = vP02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_24 : Nodes.pack (P.drop 24) 11946 20 0 2 0 = vP02_24 :=
  Nodes.suffix (start := 24) (count := 12) qP02_36 pP02_24

private noncomputable def vP02_12 : Nat :=
  fastBlock! P 11946 20 0 2 12 12 vP02_24

private theorem pP02_12 :
    Nodes.pack ((P.drop 12).take 12) 11946 20 0 2 vP02_24 = vP02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_12 : Nodes.pack (P.drop 12) 11946 20 0 2 0 = vP02_12 :=
  Nodes.suffix (start := 12) (count := 12) qP02_24 pP02_12

private noncomputable def vP02_0 : Nat :=
  fastBlock! P 11946 20 0 2 0 12 vP02_12

private theorem pP02_0 :
    Nodes.pack (P.take 12) 11946 20 0 2 vP02_12 = vP02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP02_0 : Nodes.pack P 11946 20 0 2 0 = vP02_0 :=
  Nodes.first (count := 12) qP02_12 pP02_0

private noncomputable def vQ02_180 : Nat :=
  fastBlock! Q 11946 20 0 2 180 9 0

private theorem qQ02_180 : Nodes.pack (Q.drop 180) 11946 20 0 2 0 = vQ02_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ02_168 : Nat :=
  fastBlock! Q 11946 20 0 2 168 12 vQ02_180

private theorem pQ02_168 :
    Nodes.pack ((Q.drop 168).take 12) 11946 20 0 2 vQ02_180 = vQ02_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_168 : Nodes.pack (Q.drop 168) 11946 20 0 2 0 = vQ02_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ02_180 pQ02_168

private noncomputable def vQ02_156 : Nat :=
  fastBlock! Q 11946 20 0 2 156 12 vQ02_168

private theorem pQ02_156 :
    Nodes.pack ((Q.drop 156).take 12) 11946 20 0 2 vQ02_168 = vQ02_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_156 : Nodes.pack (Q.drop 156) 11946 20 0 2 0 = vQ02_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ02_168 pQ02_156

private noncomputable def vQ02_144 : Nat :=
  fastBlock! Q 11946 20 0 2 144 12 vQ02_156

private theorem pQ02_144 :
    Nodes.pack ((Q.drop 144).take 12) 11946 20 0 2 vQ02_156 = vQ02_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_144 : Nodes.pack (Q.drop 144) 11946 20 0 2 0 = vQ02_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ02_156 pQ02_144

private noncomputable def vQ02_132 : Nat :=
  fastBlock! Q 11946 20 0 2 132 12 vQ02_144

private theorem pQ02_132 :
    Nodes.pack ((Q.drop 132).take 12) 11946 20 0 2 vQ02_144 = vQ02_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_132 : Nodes.pack (Q.drop 132) 11946 20 0 2 0 = vQ02_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ02_144 pQ02_132

private noncomputable def vQ02_120 : Nat :=
  fastBlock! Q 11946 20 0 2 120 12 vQ02_132

private theorem pQ02_120 :
    Nodes.pack ((Q.drop 120).take 12) 11946 20 0 2 vQ02_132 = vQ02_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_120 : Nodes.pack (Q.drop 120) 11946 20 0 2 0 = vQ02_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ02_132 pQ02_120

private noncomputable def vQ02_108 : Nat :=
  fastBlock! Q 11946 20 0 2 108 12 vQ02_120

private theorem pQ02_108 :
    Nodes.pack ((Q.drop 108).take 12) 11946 20 0 2 vQ02_120 = vQ02_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_108 : Nodes.pack (Q.drop 108) 11946 20 0 2 0 = vQ02_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ02_120 pQ02_108

private noncomputable def vQ02_96 : Nat :=
  fastBlock! Q 11946 20 0 2 96 12 vQ02_108

private theorem pQ02_96 :
    Nodes.pack ((Q.drop 96).take 12) 11946 20 0 2 vQ02_108 = vQ02_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_96 : Nodes.pack (Q.drop 96) 11946 20 0 2 0 = vQ02_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ02_108 pQ02_96

private noncomputable def vQ02_84 : Nat :=
  fastBlock! Q 11946 20 0 2 84 12 vQ02_96

private theorem pQ02_84 :
    Nodes.pack ((Q.drop 84).take 12) 11946 20 0 2 vQ02_96 = vQ02_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_84 : Nodes.pack (Q.drop 84) 11946 20 0 2 0 = vQ02_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ02_96 pQ02_84

private noncomputable def vQ02_72 : Nat :=
  fastBlock! Q 11946 20 0 2 72 12 vQ02_84

private theorem pQ02_72 :
    Nodes.pack ((Q.drop 72).take 12) 11946 20 0 2 vQ02_84 = vQ02_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_72 : Nodes.pack (Q.drop 72) 11946 20 0 2 0 = vQ02_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ02_84 pQ02_72

private noncomputable def vQ02_60 : Nat :=
  fastBlock! Q 11946 20 0 2 60 12 vQ02_72

private theorem pQ02_60 :
    Nodes.pack ((Q.drop 60).take 12) 11946 20 0 2 vQ02_72 = vQ02_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_60 : Nodes.pack (Q.drop 60) 11946 20 0 2 0 = vQ02_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ02_72 pQ02_60

private noncomputable def vQ02_48 : Nat :=
  fastBlock! Q 11946 20 0 2 48 12 vQ02_60

private theorem pQ02_48 :
    Nodes.pack ((Q.drop 48).take 12) 11946 20 0 2 vQ02_60 = vQ02_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_48 : Nodes.pack (Q.drop 48) 11946 20 0 2 0 = vQ02_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ02_60 pQ02_48

private noncomputable def vQ02_36 : Nat :=
  fastBlock! Q 11946 20 0 2 36 12 vQ02_48

private theorem pQ02_36 :
    Nodes.pack ((Q.drop 36).take 12) 11946 20 0 2 vQ02_48 = vQ02_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_36 : Nodes.pack (Q.drop 36) 11946 20 0 2 0 = vQ02_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ02_48 pQ02_36

private noncomputable def vQ02_24 : Nat :=
  fastBlock! Q 11946 20 0 2 24 12 vQ02_36

private theorem pQ02_24 :
    Nodes.pack ((Q.drop 24).take 12) 11946 20 0 2 vQ02_36 = vQ02_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_24 : Nodes.pack (Q.drop 24) 11946 20 0 2 0 = vQ02_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ02_36 pQ02_24

private noncomputable def vQ02_12 : Nat :=
  fastBlock! Q 11946 20 0 2 12 12 vQ02_24

private theorem pQ02_12 :
    Nodes.pack ((Q.drop 12).take 12) 11946 20 0 2 vQ02_24 = vQ02_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_12 : Nodes.pack (Q.drop 12) 11946 20 0 2 0 = vQ02_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ02_24 pQ02_12

private noncomputable def vQ02_0 : Nat :=
  fastBlock! Q 11946 20 0 2 0 12 vQ02_12

private theorem pQ02_0 :
    Nodes.pack (Q.take 12) 11946 20 0 2 vQ02_12 = vQ02_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ02_0 : Nodes.pack Q 11946 20 0 2 0 = vQ02_0 :=
  Nodes.first (count := 12) qQ02_12 pQ02_0

theorem verifyB02 : Nodes.widePack P 11946 20 0 2 0 = Nodes.widePack Q 11946 20 0 2 0 := by
  exact (Nodes.widePack_eq P 11946 20 0 2 0).trans
    (qP02_0.trans ((show vP02_0 = vQ02_0 from rfl).trans
      (qQ02_0.symm.trans (Nodes.widePack_eq Q 11946 20 0 2 0).symm)))

private noncomputable def vP05_180 : Nat :=
  fastBlock! P 11946 17 0 5 180 9 0

private theorem qP05_180 : Nodes.pack (P.drop 180) 11946 17 0 5 0 = vP05_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP05_168 : Nat :=
  fastBlock! P 11946 17 0 5 168 12 vP05_180

private theorem pP05_168 :
    Nodes.pack ((P.drop 168).take 12) 11946 17 0 5 vP05_180 = vP05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_168 : Nodes.pack (P.drop 168) 11946 17 0 5 0 = vP05_168 :=
  Nodes.suffix (start := 168) (count := 12) qP05_180 pP05_168

private noncomputable def vP05_156 : Nat :=
  fastBlock! P 11946 17 0 5 156 12 vP05_168

private theorem pP05_156 :
    Nodes.pack ((P.drop 156).take 12) 11946 17 0 5 vP05_168 = vP05_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_156 : Nodes.pack (P.drop 156) 11946 17 0 5 0 = vP05_156 :=
  Nodes.suffix (start := 156) (count := 12) qP05_168 pP05_156

private noncomputable def vP05_144 : Nat :=
  fastBlock! P 11946 17 0 5 144 12 vP05_156

private theorem pP05_144 :
    Nodes.pack ((P.drop 144).take 12) 11946 17 0 5 vP05_156 = vP05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_144 : Nodes.pack (P.drop 144) 11946 17 0 5 0 = vP05_144 :=
  Nodes.suffix (start := 144) (count := 12) qP05_156 pP05_144

private noncomputable def vP05_132 : Nat :=
  fastBlock! P 11946 17 0 5 132 12 vP05_144

private theorem pP05_132 :
    Nodes.pack ((P.drop 132).take 12) 11946 17 0 5 vP05_144 = vP05_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_132 : Nodes.pack (P.drop 132) 11946 17 0 5 0 = vP05_132 :=
  Nodes.suffix (start := 132) (count := 12) qP05_144 pP05_132

private noncomputable def vP05_120 : Nat :=
  fastBlock! P 11946 17 0 5 120 12 vP05_132

private theorem pP05_120 :
    Nodes.pack ((P.drop 120).take 12) 11946 17 0 5 vP05_132 = vP05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_120 : Nodes.pack (P.drop 120) 11946 17 0 5 0 = vP05_120 :=
  Nodes.suffix (start := 120) (count := 12) qP05_132 pP05_120

private noncomputable def vP05_108 : Nat :=
  fastBlock! P 11946 17 0 5 108 12 vP05_120

private theorem pP05_108 :
    Nodes.pack ((P.drop 108).take 12) 11946 17 0 5 vP05_120 = vP05_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_108 : Nodes.pack (P.drop 108) 11946 17 0 5 0 = vP05_108 :=
  Nodes.suffix (start := 108) (count := 12) qP05_120 pP05_108

private noncomputable def vP05_96 : Nat :=
  fastBlock! P 11946 17 0 5 96 12 vP05_108

private theorem pP05_96 :
    Nodes.pack ((P.drop 96).take 12) 11946 17 0 5 vP05_108 = vP05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_96 : Nodes.pack (P.drop 96) 11946 17 0 5 0 = vP05_96 :=
  Nodes.suffix (start := 96) (count := 12) qP05_108 pP05_96

private noncomputable def vP05_84 : Nat :=
  fastBlock! P 11946 17 0 5 84 12 vP05_96

private theorem pP05_84 :
    Nodes.pack ((P.drop 84).take 12) 11946 17 0 5 vP05_96 = vP05_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_84 : Nodes.pack (P.drop 84) 11946 17 0 5 0 = vP05_84 :=
  Nodes.suffix (start := 84) (count := 12) qP05_96 pP05_84

private noncomputable def vP05_72 : Nat :=
  fastBlock! P 11946 17 0 5 72 12 vP05_84

private theorem pP05_72 :
    Nodes.pack ((P.drop 72).take 12) 11946 17 0 5 vP05_84 = vP05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_72 : Nodes.pack (P.drop 72) 11946 17 0 5 0 = vP05_72 :=
  Nodes.suffix (start := 72) (count := 12) qP05_84 pP05_72

private noncomputable def vP05_60 : Nat :=
  fastBlock! P 11946 17 0 5 60 12 vP05_72

private theorem pP05_60 :
    Nodes.pack ((P.drop 60).take 12) 11946 17 0 5 vP05_72 = vP05_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_60 : Nodes.pack (P.drop 60) 11946 17 0 5 0 = vP05_60 :=
  Nodes.suffix (start := 60) (count := 12) qP05_72 pP05_60

private noncomputable def vP05_48 : Nat :=
  fastBlock! P 11946 17 0 5 48 12 vP05_60

private theorem pP05_48 :
    Nodes.pack ((P.drop 48).take 12) 11946 17 0 5 vP05_60 = vP05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_48 : Nodes.pack (P.drop 48) 11946 17 0 5 0 = vP05_48 :=
  Nodes.suffix (start := 48) (count := 12) qP05_60 pP05_48

private noncomputable def vP05_36 : Nat :=
  fastBlock! P 11946 17 0 5 36 12 vP05_48

private theorem pP05_36 :
    Nodes.pack ((P.drop 36).take 12) 11946 17 0 5 vP05_48 = vP05_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_36 : Nodes.pack (P.drop 36) 11946 17 0 5 0 = vP05_36 :=
  Nodes.suffix (start := 36) (count := 12) qP05_48 pP05_36

private noncomputable def vP05_24 : Nat :=
  fastBlock! P 11946 17 0 5 24 12 vP05_36

private theorem pP05_24 :
    Nodes.pack ((P.drop 24).take 12) 11946 17 0 5 vP05_36 = vP05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_24 : Nodes.pack (P.drop 24) 11946 17 0 5 0 = vP05_24 :=
  Nodes.suffix (start := 24) (count := 12) qP05_36 pP05_24

private noncomputable def vP05_12 : Nat :=
  fastBlock! P 11946 17 0 5 12 12 vP05_24

private theorem pP05_12 :
    Nodes.pack ((P.drop 12).take 12) 11946 17 0 5 vP05_24 = vP05_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_12 : Nodes.pack (P.drop 12) 11946 17 0 5 0 = vP05_12 :=
  Nodes.suffix (start := 12) (count := 12) qP05_24 pP05_12

private noncomputable def vP05_0 : Nat :=
  fastBlock! P 11946 17 0 5 0 12 vP05_12

private theorem pP05_0 :
    Nodes.pack (P.take 12) 11946 17 0 5 vP05_12 = vP05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP05_0 : Nodes.pack P 11946 17 0 5 0 = vP05_0 :=
  Nodes.first (count := 12) qP05_12 pP05_0

private noncomputable def vQ05_180 : Nat :=
  fastBlock! Q 11946 17 0 5 180 9 0

private theorem qQ05_180 : Nodes.pack (Q.drop 180) 11946 17 0 5 0 = vQ05_180 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ05_168 : Nat :=
  fastBlock! Q 11946 17 0 5 168 12 vQ05_180

private theorem pQ05_168 :
    Nodes.pack ((Q.drop 168).take 12) 11946 17 0 5 vQ05_180 = vQ05_168 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_168 : Nodes.pack (Q.drop 168) 11946 17 0 5 0 = vQ05_168 :=
  Nodes.suffix (start := 168) (count := 12) qQ05_180 pQ05_168

private noncomputable def vQ05_156 : Nat :=
  fastBlock! Q 11946 17 0 5 156 12 vQ05_168

private theorem pQ05_156 :
    Nodes.pack ((Q.drop 156).take 12) 11946 17 0 5 vQ05_168 = vQ05_156 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_156 : Nodes.pack (Q.drop 156) 11946 17 0 5 0 = vQ05_156 :=
  Nodes.suffix (start := 156) (count := 12) qQ05_168 pQ05_156

private noncomputable def vQ05_144 : Nat :=
  fastBlock! Q 11946 17 0 5 144 12 vQ05_156

private theorem pQ05_144 :
    Nodes.pack ((Q.drop 144).take 12) 11946 17 0 5 vQ05_156 = vQ05_144 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_144 : Nodes.pack (Q.drop 144) 11946 17 0 5 0 = vQ05_144 :=
  Nodes.suffix (start := 144) (count := 12) qQ05_156 pQ05_144

private noncomputable def vQ05_132 : Nat :=
  fastBlock! Q 11946 17 0 5 132 12 vQ05_144

private theorem pQ05_132 :
    Nodes.pack ((Q.drop 132).take 12) 11946 17 0 5 vQ05_144 = vQ05_132 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_132 : Nodes.pack (Q.drop 132) 11946 17 0 5 0 = vQ05_132 :=
  Nodes.suffix (start := 132) (count := 12) qQ05_144 pQ05_132

private noncomputable def vQ05_120 : Nat :=
  fastBlock! Q 11946 17 0 5 120 12 vQ05_132

private theorem pQ05_120 :
    Nodes.pack ((Q.drop 120).take 12) 11946 17 0 5 vQ05_132 = vQ05_120 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_120 : Nodes.pack (Q.drop 120) 11946 17 0 5 0 = vQ05_120 :=
  Nodes.suffix (start := 120) (count := 12) qQ05_132 pQ05_120

private noncomputable def vQ05_108 : Nat :=
  fastBlock! Q 11946 17 0 5 108 12 vQ05_120

private theorem pQ05_108 :
    Nodes.pack ((Q.drop 108).take 12) 11946 17 0 5 vQ05_120 = vQ05_108 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_108 : Nodes.pack (Q.drop 108) 11946 17 0 5 0 = vQ05_108 :=
  Nodes.suffix (start := 108) (count := 12) qQ05_120 pQ05_108

private noncomputable def vQ05_96 : Nat :=
  fastBlock! Q 11946 17 0 5 96 12 vQ05_108

private theorem pQ05_96 :
    Nodes.pack ((Q.drop 96).take 12) 11946 17 0 5 vQ05_108 = vQ05_96 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_96 : Nodes.pack (Q.drop 96) 11946 17 0 5 0 = vQ05_96 :=
  Nodes.suffix (start := 96) (count := 12) qQ05_108 pQ05_96

private noncomputable def vQ05_84 : Nat :=
  fastBlock! Q 11946 17 0 5 84 12 vQ05_96

private theorem pQ05_84 :
    Nodes.pack ((Q.drop 84).take 12) 11946 17 0 5 vQ05_96 = vQ05_84 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_84 : Nodes.pack (Q.drop 84) 11946 17 0 5 0 = vQ05_84 :=
  Nodes.suffix (start := 84) (count := 12) qQ05_96 pQ05_84

private noncomputable def vQ05_72 : Nat :=
  fastBlock! Q 11946 17 0 5 72 12 vQ05_84

private theorem pQ05_72 :
    Nodes.pack ((Q.drop 72).take 12) 11946 17 0 5 vQ05_84 = vQ05_72 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_72 : Nodes.pack (Q.drop 72) 11946 17 0 5 0 = vQ05_72 :=
  Nodes.suffix (start := 72) (count := 12) qQ05_84 pQ05_72

private noncomputable def vQ05_60 : Nat :=
  fastBlock! Q 11946 17 0 5 60 12 vQ05_72

private theorem pQ05_60 :
    Nodes.pack ((Q.drop 60).take 12) 11946 17 0 5 vQ05_72 = vQ05_60 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_60 : Nodes.pack (Q.drop 60) 11946 17 0 5 0 = vQ05_60 :=
  Nodes.suffix (start := 60) (count := 12) qQ05_72 pQ05_60

private noncomputable def vQ05_48 : Nat :=
  fastBlock! Q 11946 17 0 5 48 12 vQ05_60

private theorem pQ05_48 :
    Nodes.pack ((Q.drop 48).take 12) 11946 17 0 5 vQ05_60 = vQ05_48 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_48 : Nodes.pack (Q.drop 48) 11946 17 0 5 0 = vQ05_48 :=
  Nodes.suffix (start := 48) (count := 12) qQ05_60 pQ05_48

private noncomputable def vQ05_36 : Nat :=
  fastBlock! Q 11946 17 0 5 36 12 vQ05_48

private theorem pQ05_36 :
    Nodes.pack ((Q.drop 36).take 12) 11946 17 0 5 vQ05_48 = vQ05_36 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_36 : Nodes.pack (Q.drop 36) 11946 17 0 5 0 = vQ05_36 :=
  Nodes.suffix (start := 36) (count := 12) qQ05_48 pQ05_36

private noncomputable def vQ05_24 : Nat :=
  fastBlock! Q 11946 17 0 5 24 12 vQ05_36

private theorem pQ05_24 :
    Nodes.pack ((Q.drop 24).take 12) 11946 17 0 5 vQ05_36 = vQ05_24 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_24 : Nodes.pack (Q.drop 24) 11946 17 0 5 0 = vQ05_24 :=
  Nodes.suffix (start := 24) (count := 12) qQ05_36 pQ05_24

private noncomputable def vQ05_12 : Nat :=
  fastBlock! Q 11946 17 0 5 12 12 vQ05_24

private theorem pQ05_12 :
    Nodes.pack ((Q.drop 12).take 12) 11946 17 0 5 vQ05_24 = vQ05_12 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_12 : Nodes.pack (Q.drop 12) 11946 17 0 5 0 = vQ05_12 :=
  Nodes.suffix (start := 12) (count := 12) qQ05_24 pQ05_12

private noncomputable def vQ05_0 : Nat :=
  fastBlock! Q 11946 17 0 5 0 12 vQ05_12

private theorem pQ05_0 :
    Nodes.pack (Q.take 12) 11946 17 0 5 vQ05_12 = vQ05_0 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ05_0 : Nodes.pack Q 11946 17 0 5 0 = vQ05_0 :=
  Nodes.first (count := 12) qQ05_12 pQ05_0

theorem verifyB05 : Nodes.widePack P 11946 17 0 5 0 = Nodes.widePack Q 11946 17 0 5 0 := by
  exact (Nodes.widePack_eq P 11946 17 0 5 0).trans
    (qP05_0.trans ((show vP05_0 = vQ05_0 from rfl).trans
      (qQ05_0.symm.trans (Nodes.widePack_eq Q 11946 17 0 5 0).symm)))

end Erdos699.Peaks.Eight.Ord0162.P188
