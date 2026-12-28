module

public import Erdos699.EightOrd0162Poly188BR3T4QEdges

/-!
# Rows 126 through 188 for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ34_186 : Nat :=
  fastBlock! Q 11946 54 3 4 186 3 0

private theorem qQ34_186 : Nodes.pack (Q.drop 186) 11946 54 3 4 0 = vQ34_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ34_182 : Nat :=
  fastBlock! Q 11946 54 3 4 182 4 vQ34_186

private theorem pQ34_182 :
    Nodes.pack ((Q.drop 182).take 4) 11946 54 3 4 vQ34_186 = vQ34_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_182 : Nodes.pack (Q.drop 182) 11946 54 3 4 0 = vQ34_182 :=
  Nodes.suffix (start := 182) (count := 4) qQ34_186 pQ34_182

private noncomputable def vQ34_178 : Nat :=
  fastBlock! Q 11946 54 3 4 178 4 vQ34_182

private theorem pQ34_178 :
    Nodes.pack ((Q.drop 178).take 4) 11946 54 3 4 vQ34_182 = vQ34_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_178 : Nodes.pack (Q.drop 178) 11946 54 3 4 0 = vQ34_178 :=
  Nodes.suffix (start := 178) (count := 4) qQ34_182 pQ34_178

private noncomputable def vQ34_174 : Nat :=
  fastBlock! Q 11946 54 3 4 174 4 vQ34_178

private theorem pQ34_174 :
    Nodes.pack ((Q.drop 174).take 4) 11946 54 3 4 vQ34_178 = vQ34_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_174 : Nodes.pack (Q.drop 174) 11946 54 3 4 0 = vQ34_174 :=
  Nodes.suffix (start := 174) (count := 4) qQ34_178 pQ34_174

private noncomputable def vQ34_170 : Nat :=
  fastBlock! Q 11946 54 3 4 170 4 vQ34_174

private theorem pQ34_170 :
    Nodes.pack ((Q.drop 170).take 4) 11946 54 3 4 vQ34_174 = vQ34_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_170 : Nodes.pack (Q.drop 170) 11946 54 3 4 0 = vQ34_170 :=
  Nodes.suffix (start := 170) (count := 4) qQ34_174 pQ34_170

private noncomputable def vQ34_166 : Nat :=
  fastBlock! Q 11946 54 3 4 166 4 vQ34_170

private theorem pQ34_166 :
    Nodes.pack ((Q.drop 166).take 4) 11946 54 3 4 vQ34_170 = vQ34_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_166 : Nodes.pack (Q.drop 166) 11946 54 3 4 0 = vQ34_166 :=
  Nodes.suffix (start := 166) (count := 4) qQ34_170 pQ34_166

private noncomputable def vQ34_162 : Nat :=
  fastBlock! Q 11946 54 3 4 162 4 vQ34_166

private theorem pQ34_162 :
    Nodes.pack ((Q.drop 162).take 4) 11946 54 3 4 vQ34_166 = vQ34_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_162 : Nodes.pack (Q.drop 162) 11946 54 3 4 0 = vQ34_162 :=
  Nodes.suffix (start := 162) (count := 4) qQ34_166 pQ34_162

private noncomputable def vQ34_158 : Nat :=
  fastBlock! Q 11946 54 3 4 158 4 vQ34_162

private theorem pQ34_158 :
    Nodes.pack ((Q.drop 158).take 4) 11946 54 3 4 vQ34_162 = vQ34_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_158 : Nodes.pack (Q.drop 158) 11946 54 3 4 0 = vQ34_158 :=
  Nodes.suffix (start := 158) (count := 4) qQ34_162 pQ34_158

private noncomputable def vQ34_154 : Nat :=
  fastBlock! Q 11946 54 3 4 154 4 vQ34_158

private theorem pQ34_154 :
    Nodes.pack ((Q.drop 154).take 4) 11946 54 3 4 vQ34_158 = vQ34_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_154 : Nodes.pack (Q.drop 154) 11946 54 3 4 0 = vQ34_154 :=
  Nodes.suffix (start := 154) (count := 4) qQ34_158 pQ34_154

private noncomputable def vQ34_150 : Nat :=
  fastBlock! Q 11946 54 3 4 150 4 vQ34_154

private theorem pQ34_150 :
    Nodes.pack ((Q.drop 150).take 4) 11946 54 3 4 vQ34_154 = vQ34_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_150 : Nodes.pack (Q.drop 150) 11946 54 3 4 0 = vQ34_150 :=
  Nodes.suffix (start := 150) (count := 4) qQ34_154 pQ34_150

private noncomputable def vQ34_146 : Nat :=
  fastBlock! Q 11946 54 3 4 146 4 vQ34_150

private theorem pQ34_146 :
    Nodes.pack ((Q.drop 146).take 4) 11946 54 3 4 vQ34_150 = vQ34_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_146 : Nodes.pack (Q.drop 146) 11946 54 3 4 0 = vQ34_146 :=
  Nodes.suffix (start := 146) (count := 4) qQ34_150 pQ34_146

private noncomputable def vQ34_142 : Nat :=
  fastBlock! Q 11946 54 3 4 142 4 vQ34_146

private theorem pQ34_142 :
    Nodes.pack ((Q.drop 142).take 4) 11946 54 3 4 vQ34_146 = vQ34_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_142 : Nodes.pack (Q.drop 142) 11946 54 3 4 0 = vQ34_142 :=
  Nodes.suffix (start := 142) (count := 4) qQ34_146 pQ34_142

private noncomputable def vQ34_138 : Nat :=
  fastBlock! Q 11946 54 3 4 138 4 vQ34_142

private theorem pQ34_138 :
    Nodes.pack ((Q.drop 138).take 4) 11946 54 3 4 vQ34_142 = vQ34_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_138 : Nodes.pack (Q.drop 138) 11946 54 3 4 0 = vQ34_138 :=
  Nodes.suffix (start := 138) (count := 4) qQ34_142 pQ34_138

private noncomputable def vQ34_134 : Nat :=
  fastBlock! Q 11946 54 3 4 134 4 vQ34_138

private theorem pQ34_134 :
    Nodes.pack ((Q.drop 134).take 4) 11946 54 3 4 vQ34_138 = vQ34_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_134 : Nodes.pack (Q.drop 134) 11946 54 3 4 0 = vQ34_134 :=
  Nodes.suffix (start := 134) (count := 4) qQ34_138 pQ34_134

private noncomputable def vQ34_130 : Nat :=
  fastBlock! Q 11946 54 3 4 130 4 vQ34_134

private theorem pQ34_130 :
    Nodes.pack ((Q.drop 130).take 4) 11946 54 3 4 vQ34_134 = vQ34_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_130 : Nodes.pack (Q.drop 130) 11946 54 3 4 0 = vQ34_130 :=
  Nodes.suffix (start := 130) (count := 4) qQ34_134 pQ34_130

private theorem pQ34_126 :
    Nodes.pack ((Q.drop 126).take 4) 11946 54 3 4 vQ34_130 = vQ34_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ34_126 : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126 :=
  Nodes.suffix (start := 126) (count := 4) qQ34_130 pQ34_126

end Erdos699.Peaks.Eight.Ord0162.P188
