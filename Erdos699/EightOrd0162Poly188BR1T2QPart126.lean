module

public import Erdos699.EightOrd0162Poly188BR1T2QEdges

/-!
# Rows 126 through 188 for form B, table Q, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ12_186 : Nat :=
  fastBlock! Q 11946 47 1 2 186 3 0

private theorem qQ12_186 : Nodes.pack (Q.drop 186) 11946 47 1 2 0 = vQ12_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ12_182 : Nat :=
  fastBlock! Q 11946 47 1 2 182 4 vQ12_186

private theorem pQ12_182 :
    Nodes.pack ((Q.drop 182).take 4) 11946 47 1 2 vQ12_186 = vQ12_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_182 : Nodes.pack (Q.drop 182) 11946 47 1 2 0 = vQ12_182 :=
  Nodes.suffix (start := 182) (count := 4) qQ12_186 pQ12_182

private noncomputable def vQ12_178 : Nat :=
  fastBlock! Q 11946 47 1 2 178 4 vQ12_182

private theorem pQ12_178 :
    Nodes.pack ((Q.drop 178).take 4) 11946 47 1 2 vQ12_182 = vQ12_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_178 : Nodes.pack (Q.drop 178) 11946 47 1 2 0 = vQ12_178 :=
  Nodes.suffix (start := 178) (count := 4) qQ12_182 pQ12_178

private noncomputable def vQ12_174 : Nat :=
  fastBlock! Q 11946 47 1 2 174 4 vQ12_178

private theorem pQ12_174 :
    Nodes.pack ((Q.drop 174).take 4) 11946 47 1 2 vQ12_178 = vQ12_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_174 : Nodes.pack (Q.drop 174) 11946 47 1 2 0 = vQ12_174 :=
  Nodes.suffix (start := 174) (count := 4) qQ12_178 pQ12_174

private noncomputable def vQ12_170 : Nat :=
  fastBlock! Q 11946 47 1 2 170 4 vQ12_174

private theorem pQ12_170 :
    Nodes.pack ((Q.drop 170).take 4) 11946 47 1 2 vQ12_174 = vQ12_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_170 : Nodes.pack (Q.drop 170) 11946 47 1 2 0 = vQ12_170 :=
  Nodes.suffix (start := 170) (count := 4) qQ12_174 pQ12_170

private noncomputable def vQ12_166 : Nat :=
  fastBlock! Q 11946 47 1 2 166 4 vQ12_170

private theorem pQ12_166 :
    Nodes.pack ((Q.drop 166).take 4) 11946 47 1 2 vQ12_170 = vQ12_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_166 : Nodes.pack (Q.drop 166) 11946 47 1 2 0 = vQ12_166 :=
  Nodes.suffix (start := 166) (count := 4) qQ12_170 pQ12_166

private noncomputable def vQ12_162 : Nat :=
  fastBlock! Q 11946 47 1 2 162 4 vQ12_166

private theorem pQ12_162 :
    Nodes.pack ((Q.drop 162).take 4) 11946 47 1 2 vQ12_166 = vQ12_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_162 : Nodes.pack (Q.drop 162) 11946 47 1 2 0 = vQ12_162 :=
  Nodes.suffix (start := 162) (count := 4) qQ12_166 pQ12_162

private noncomputable def vQ12_158 : Nat :=
  fastBlock! Q 11946 47 1 2 158 4 vQ12_162

private theorem pQ12_158 :
    Nodes.pack ((Q.drop 158).take 4) 11946 47 1 2 vQ12_162 = vQ12_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_158 : Nodes.pack (Q.drop 158) 11946 47 1 2 0 = vQ12_158 :=
  Nodes.suffix (start := 158) (count := 4) qQ12_162 pQ12_158

private noncomputable def vQ12_154 : Nat :=
  fastBlock! Q 11946 47 1 2 154 4 vQ12_158

private theorem pQ12_154 :
    Nodes.pack ((Q.drop 154).take 4) 11946 47 1 2 vQ12_158 = vQ12_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_154 : Nodes.pack (Q.drop 154) 11946 47 1 2 0 = vQ12_154 :=
  Nodes.suffix (start := 154) (count := 4) qQ12_158 pQ12_154

private noncomputable def vQ12_150 : Nat :=
  fastBlock! Q 11946 47 1 2 150 4 vQ12_154

private theorem pQ12_150 :
    Nodes.pack ((Q.drop 150).take 4) 11946 47 1 2 vQ12_154 = vQ12_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_150 : Nodes.pack (Q.drop 150) 11946 47 1 2 0 = vQ12_150 :=
  Nodes.suffix (start := 150) (count := 4) qQ12_154 pQ12_150

private noncomputable def vQ12_146 : Nat :=
  fastBlock! Q 11946 47 1 2 146 4 vQ12_150

private theorem pQ12_146 :
    Nodes.pack ((Q.drop 146).take 4) 11946 47 1 2 vQ12_150 = vQ12_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_146 : Nodes.pack (Q.drop 146) 11946 47 1 2 0 = vQ12_146 :=
  Nodes.suffix (start := 146) (count := 4) qQ12_150 pQ12_146

private noncomputable def vQ12_142 : Nat :=
  fastBlock! Q 11946 47 1 2 142 4 vQ12_146

private theorem pQ12_142 :
    Nodes.pack ((Q.drop 142).take 4) 11946 47 1 2 vQ12_146 = vQ12_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_142 : Nodes.pack (Q.drop 142) 11946 47 1 2 0 = vQ12_142 :=
  Nodes.suffix (start := 142) (count := 4) qQ12_146 pQ12_142

private noncomputable def vQ12_138 : Nat :=
  fastBlock! Q 11946 47 1 2 138 4 vQ12_142

private theorem pQ12_138 :
    Nodes.pack ((Q.drop 138).take 4) 11946 47 1 2 vQ12_142 = vQ12_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_138 : Nodes.pack (Q.drop 138) 11946 47 1 2 0 = vQ12_138 :=
  Nodes.suffix (start := 138) (count := 4) qQ12_142 pQ12_138

private noncomputable def vQ12_134 : Nat :=
  fastBlock! Q 11946 47 1 2 134 4 vQ12_138

private theorem pQ12_134 :
    Nodes.pack ((Q.drop 134).take 4) 11946 47 1 2 vQ12_138 = vQ12_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_134 : Nodes.pack (Q.drop 134) 11946 47 1 2 0 = vQ12_134 :=
  Nodes.suffix (start := 134) (count := 4) qQ12_138 pQ12_134

private noncomputable def vQ12_130 : Nat :=
  fastBlock! Q 11946 47 1 2 130 4 vQ12_134

private theorem pQ12_130 :
    Nodes.pack ((Q.drop 130).take 4) 11946 47 1 2 vQ12_134 = vQ12_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_130 : Nodes.pack (Q.drop 130) 11946 47 1 2 0 = vQ12_130 :=
  Nodes.suffix (start := 130) (count := 4) qQ12_134 pQ12_130

private theorem pQ12_126 :
    Nodes.pack ((Q.drop 126).take 4) 11946 47 1 2 vQ12_130 = vQ12_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ12_126 : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126 :=
  Nodes.suffix (start := 126) (count := 4) qQ12_130 pQ12_126

end Erdos699.Peaks.Eight.Ord0162.P188
