module

public import Erdos699.EightOrd0162Poly188BR0T3QEdges

/-!
# Rows 126 through 188 for form B, table Q, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ03_186 : Nat :=
  fastBlock! Q 11946 47 0 3 186 3 0

private theorem qQ03_186 : Nodes.pack (Q.drop 186) 11946 47 0 3 0 = vQ03_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vQ03_182 : Nat :=
  fastBlock! Q 11946 47 0 3 182 4 vQ03_186

private theorem pQ03_182 :
    Nodes.pack ((Q.drop 182).take 4) 11946 47 0 3 vQ03_186 = vQ03_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_182 : Nodes.pack (Q.drop 182) 11946 47 0 3 0 = vQ03_182 :=
  Nodes.suffix (start := 182) (count := 4) qQ03_186 pQ03_182

private noncomputable def vQ03_178 : Nat :=
  fastBlock! Q 11946 47 0 3 178 4 vQ03_182

private theorem pQ03_178 :
    Nodes.pack ((Q.drop 178).take 4) 11946 47 0 3 vQ03_182 = vQ03_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_178 : Nodes.pack (Q.drop 178) 11946 47 0 3 0 = vQ03_178 :=
  Nodes.suffix (start := 178) (count := 4) qQ03_182 pQ03_178

private noncomputable def vQ03_174 : Nat :=
  fastBlock! Q 11946 47 0 3 174 4 vQ03_178

private theorem pQ03_174 :
    Nodes.pack ((Q.drop 174).take 4) 11946 47 0 3 vQ03_178 = vQ03_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_174 : Nodes.pack (Q.drop 174) 11946 47 0 3 0 = vQ03_174 :=
  Nodes.suffix (start := 174) (count := 4) qQ03_178 pQ03_174

private noncomputable def vQ03_170 : Nat :=
  fastBlock! Q 11946 47 0 3 170 4 vQ03_174

private theorem pQ03_170 :
    Nodes.pack ((Q.drop 170).take 4) 11946 47 0 3 vQ03_174 = vQ03_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_170 : Nodes.pack (Q.drop 170) 11946 47 0 3 0 = vQ03_170 :=
  Nodes.suffix (start := 170) (count := 4) qQ03_174 pQ03_170

private noncomputable def vQ03_166 : Nat :=
  fastBlock! Q 11946 47 0 3 166 4 vQ03_170

private theorem pQ03_166 :
    Nodes.pack ((Q.drop 166).take 4) 11946 47 0 3 vQ03_170 = vQ03_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_166 : Nodes.pack (Q.drop 166) 11946 47 0 3 0 = vQ03_166 :=
  Nodes.suffix (start := 166) (count := 4) qQ03_170 pQ03_166

private noncomputable def vQ03_162 : Nat :=
  fastBlock! Q 11946 47 0 3 162 4 vQ03_166

private theorem pQ03_162 :
    Nodes.pack ((Q.drop 162).take 4) 11946 47 0 3 vQ03_166 = vQ03_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_162 : Nodes.pack (Q.drop 162) 11946 47 0 3 0 = vQ03_162 :=
  Nodes.suffix (start := 162) (count := 4) qQ03_166 pQ03_162

private noncomputable def vQ03_158 : Nat :=
  fastBlock! Q 11946 47 0 3 158 4 vQ03_162

private theorem pQ03_158 :
    Nodes.pack ((Q.drop 158).take 4) 11946 47 0 3 vQ03_162 = vQ03_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_158 : Nodes.pack (Q.drop 158) 11946 47 0 3 0 = vQ03_158 :=
  Nodes.suffix (start := 158) (count := 4) qQ03_162 pQ03_158

private noncomputable def vQ03_154 : Nat :=
  fastBlock! Q 11946 47 0 3 154 4 vQ03_158

private theorem pQ03_154 :
    Nodes.pack ((Q.drop 154).take 4) 11946 47 0 3 vQ03_158 = vQ03_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_154 : Nodes.pack (Q.drop 154) 11946 47 0 3 0 = vQ03_154 :=
  Nodes.suffix (start := 154) (count := 4) qQ03_158 pQ03_154

private noncomputable def vQ03_150 : Nat :=
  fastBlock! Q 11946 47 0 3 150 4 vQ03_154

private theorem pQ03_150 :
    Nodes.pack ((Q.drop 150).take 4) 11946 47 0 3 vQ03_154 = vQ03_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_150 : Nodes.pack (Q.drop 150) 11946 47 0 3 0 = vQ03_150 :=
  Nodes.suffix (start := 150) (count := 4) qQ03_154 pQ03_150

private noncomputable def vQ03_146 : Nat :=
  fastBlock! Q 11946 47 0 3 146 4 vQ03_150

private theorem pQ03_146 :
    Nodes.pack ((Q.drop 146).take 4) 11946 47 0 3 vQ03_150 = vQ03_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_146 : Nodes.pack (Q.drop 146) 11946 47 0 3 0 = vQ03_146 :=
  Nodes.suffix (start := 146) (count := 4) qQ03_150 pQ03_146

private noncomputable def vQ03_142 : Nat :=
  fastBlock! Q 11946 47 0 3 142 4 vQ03_146

private theorem pQ03_142 :
    Nodes.pack ((Q.drop 142).take 4) 11946 47 0 3 vQ03_146 = vQ03_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_142 : Nodes.pack (Q.drop 142) 11946 47 0 3 0 = vQ03_142 :=
  Nodes.suffix (start := 142) (count := 4) qQ03_146 pQ03_142

private noncomputable def vQ03_138 : Nat :=
  fastBlock! Q 11946 47 0 3 138 4 vQ03_142

private theorem pQ03_138 :
    Nodes.pack ((Q.drop 138).take 4) 11946 47 0 3 vQ03_142 = vQ03_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_138 : Nodes.pack (Q.drop 138) 11946 47 0 3 0 = vQ03_138 :=
  Nodes.suffix (start := 138) (count := 4) qQ03_142 pQ03_138

private noncomputable def vQ03_134 : Nat :=
  fastBlock! Q 11946 47 0 3 134 4 vQ03_138

private theorem pQ03_134 :
    Nodes.pack ((Q.drop 134).take 4) 11946 47 0 3 vQ03_138 = vQ03_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_134 : Nodes.pack (Q.drop 134) 11946 47 0 3 0 = vQ03_134 :=
  Nodes.suffix (start := 134) (count := 4) qQ03_138 pQ03_134

private noncomputable def vQ03_130 : Nat :=
  fastBlock! Q 11946 47 0 3 130 4 vQ03_134

private theorem pQ03_130 :
    Nodes.pack ((Q.drop 130).take 4) 11946 47 0 3 vQ03_134 = vQ03_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_130 : Nodes.pack (Q.drop 130) 11946 47 0 3 0 = vQ03_130 :=
  Nodes.suffix (start := 130) (count := 4) qQ03_134 pQ03_130

private theorem pQ03_126 :
    Nodes.pack ((Q.drop 126).take 4) 11946 47 0 3 vQ03_130 = vQ03_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ03_126 : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126 :=
  Nodes.suffix (start := 126) (count := 4) qQ03_130 pQ03_126

end Erdos699.Peaks.Eight.Ord0162.P188
