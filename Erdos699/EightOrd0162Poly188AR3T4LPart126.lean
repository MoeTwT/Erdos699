module

public import Erdos699.EightOrd0162Poly188AR3T4LEdges

/-!
# Rows 126 through 188 for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL34_186 : Nat :=
  fastBlock! L 11946 54 3 4 186 3 0

private theorem qL34_186 : Nodes.pack (L.drop 186) 11946 54 3 4 0 = vL34_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL34_182 : Nat :=
  fastBlock! L 11946 54 3 4 182 4 vL34_186

private theorem pL34_182 :
    Nodes.pack ((L.drop 182).take 4) 11946 54 3 4 vL34_186 = vL34_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_182 : Nodes.pack (L.drop 182) 11946 54 3 4 0 = vL34_182 :=
  Nodes.suffix (start := 182) (count := 4) qL34_186 pL34_182

private noncomputable def vL34_178 : Nat :=
  fastBlock! L 11946 54 3 4 178 4 vL34_182

private theorem pL34_178 :
    Nodes.pack ((L.drop 178).take 4) 11946 54 3 4 vL34_182 = vL34_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_178 : Nodes.pack (L.drop 178) 11946 54 3 4 0 = vL34_178 :=
  Nodes.suffix (start := 178) (count := 4) qL34_182 pL34_178

private noncomputable def vL34_174 : Nat :=
  fastBlock! L 11946 54 3 4 174 4 vL34_178

private theorem pL34_174 :
    Nodes.pack ((L.drop 174).take 4) 11946 54 3 4 vL34_178 = vL34_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_174 : Nodes.pack (L.drop 174) 11946 54 3 4 0 = vL34_174 :=
  Nodes.suffix (start := 174) (count := 4) qL34_178 pL34_174

private noncomputable def vL34_170 : Nat :=
  fastBlock! L 11946 54 3 4 170 4 vL34_174

private theorem pL34_170 :
    Nodes.pack ((L.drop 170).take 4) 11946 54 3 4 vL34_174 = vL34_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_170 : Nodes.pack (L.drop 170) 11946 54 3 4 0 = vL34_170 :=
  Nodes.suffix (start := 170) (count := 4) qL34_174 pL34_170

private noncomputable def vL34_166 : Nat :=
  fastBlock! L 11946 54 3 4 166 4 vL34_170

private theorem pL34_166 :
    Nodes.pack ((L.drop 166).take 4) 11946 54 3 4 vL34_170 = vL34_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_166 : Nodes.pack (L.drop 166) 11946 54 3 4 0 = vL34_166 :=
  Nodes.suffix (start := 166) (count := 4) qL34_170 pL34_166

private noncomputable def vL34_162 : Nat :=
  fastBlock! L 11946 54 3 4 162 4 vL34_166

private theorem pL34_162 :
    Nodes.pack ((L.drop 162).take 4) 11946 54 3 4 vL34_166 = vL34_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_162 : Nodes.pack (L.drop 162) 11946 54 3 4 0 = vL34_162 :=
  Nodes.suffix (start := 162) (count := 4) qL34_166 pL34_162

private noncomputable def vL34_158 : Nat :=
  fastBlock! L 11946 54 3 4 158 4 vL34_162

private theorem pL34_158 :
    Nodes.pack ((L.drop 158).take 4) 11946 54 3 4 vL34_162 = vL34_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_158 : Nodes.pack (L.drop 158) 11946 54 3 4 0 = vL34_158 :=
  Nodes.suffix (start := 158) (count := 4) qL34_162 pL34_158

private noncomputable def vL34_154 : Nat :=
  fastBlock! L 11946 54 3 4 154 4 vL34_158

private theorem pL34_154 :
    Nodes.pack ((L.drop 154).take 4) 11946 54 3 4 vL34_158 = vL34_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_154 : Nodes.pack (L.drop 154) 11946 54 3 4 0 = vL34_154 :=
  Nodes.suffix (start := 154) (count := 4) qL34_158 pL34_154

private noncomputable def vL34_150 : Nat :=
  fastBlock! L 11946 54 3 4 150 4 vL34_154

private theorem pL34_150 :
    Nodes.pack ((L.drop 150).take 4) 11946 54 3 4 vL34_154 = vL34_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_150 : Nodes.pack (L.drop 150) 11946 54 3 4 0 = vL34_150 :=
  Nodes.suffix (start := 150) (count := 4) qL34_154 pL34_150

private noncomputable def vL34_146 : Nat :=
  fastBlock! L 11946 54 3 4 146 4 vL34_150

private theorem pL34_146 :
    Nodes.pack ((L.drop 146).take 4) 11946 54 3 4 vL34_150 = vL34_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_146 : Nodes.pack (L.drop 146) 11946 54 3 4 0 = vL34_146 :=
  Nodes.suffix (start := 146) (count := 4) qL34_150 pL34_146

private noncomputable def vL34_142 : Nat :=
  fastBlock! L 11946 54 3 4 142 4 vL34_146

private theorem pL34_142 :
    Nodes.pack ((L.drop 142).take 4) 11946 54 3 4 vL34_146 = vL34_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_142 : Nodes.pack (L.drop 142) 11946 54 3 4 0 = vL34_142 :=
  Nodes.suffix (start := 142) (count := 4) qL34_146 pL34_142

private noncomputable def vL34_138 : Nat :=
  fastBlock! L 11946 54 3 4 138 4 vL34_142

private theorem pL34_138 :
    Nodes.pack ((L.drop 138).take 4) 11946 54 3 4 vL34_142 = vL34_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_138 : Nodes.pack (L.drop 138) 11946 54 3 4 0 = vL34_138 :=
  Nodes.suffix (start := 138) (count := 4) qL34_142 pL34_138

private noncomputable def vL34_134 : Nat :=
  fastBlock! L 11946 54 3 4 134 4 vL34_138

private theorem pL34_134 :
    Nodes.pack ((L.drop 134).take 4) 11946 54 3 4 vL34_138 = vL34_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_134 : Nodes.pack (L.drop 134) 11946 54 3 4 0 = vL34_134 :=
  Nodes.suffix (start := 134) (count := 4) qL34_138 pL34_134

private noncomputable def vL34_130 : Nat :=
  fastBlock! L 11946 54 3 4 130 4 vL34_134

private theorem pL34_130 :
    Nodes.pack ((L.drop 130).take 4) 11946 54 3 4 vL34_134 = vL34_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_130 : Nodes.pack (L.drop 130) 11946 54 3 4 0 = vL34_130 :=
  Nodes.suffix (start := 130) (count := 4) qL34_134 pL34_130

private theorem pL34_126 :
    Nodes.pack ((L.drop 126).take 4) 11946 54 3 4 vL34_130 = vL34_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL34_126 : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126 :=
  Nodes.suffix (start := 126) (count := 4) qL34_130 pL34_126

end Erdos699.Peaks.Eight.Ord0162.P188
