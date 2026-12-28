module

public import Erdos699.EightOrd0162Poly188AR0T3LEdges

/-!
# Rows 126 through 188 for form A, table L, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL03_186 : Nat :=
  fastBlock! L 11946 47 0 3 186 3 0

private theorem qL03_186 : Nodes.pack (L.drop 186) 11946 47 0 3 0 = vL03_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL03_182 : Nat :=
  fastBlock! L 11946 47 0 3 182 4 vL03_186

private theorem pL03_182 :
    Nodes.pack ((L.drop 182).take 4) 11946 47 0 3 vL03_186 = vL03_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_182 : Nodes.pack (L.drop 182) 11946 47 0 3 0 = vL03_182 :=
  Nodes.suffix (start := 182) (count := 4) qL03_186 pL03_182

private noncomputable def vL03_178 : Nat :=
  fastBlock! L 11946 47 0 3 178 4 vL03_182

private theorem pL03_178 :
    Nodes.pack ((L.drop 178).take 4) 11946 47 0 3 vL03_182 = vL03_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_178 : Nodes.pack (L.drop 178) 11946 47 0 3 0 = vL03_178 :=
  Nodes.suffix (start := 178) (count := 4) qL03_182 pL03_178

private noncomputable def vL03_174 : Nat :=
  fastBlock! L 11946 47 0 3 174 4 vL03_178

private theorem pL03_174 :
    Nodes.pack ((L.drop 174).take 4) 11946 47 0 3 vL03_178 = vL03_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_174 : Nodes.pack (L.drop 174) 11946 47 0 3 0 = vL03_174 :=
  Nodes.suffix (start := 174) (count := 4) qL03_178 pL03_174

private noncomputable def vL03_170 : Nat :=
  fastBlock! L 11946 47 0 3 170 4 vL03_174

private theorem pL03_170 :
    Nodes.pack ((L.drop 170).take 4) 11946 47 0 3 vL03_174 = vL03_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_170 : Nodes.pack (L.drop 170) 11946 47 0 3 0 = vL03_170 :=
  Nodes.suffix (start := 170) (count := 4) qL03_174 pL03_170

private noncomputable def vL03_166 : Nat :=
  fastBlock! L 11946 47 0 3 166 4 vL03_170

private theorem pL03_166 :
    Nodes.pack ((L.drop 166).take 4) 11946 47 0 3 vL03_170 = vL03_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_166 : Nodes.pack (L.drop 166) 11946 47 0 3 0 = vL03_166 :=
  Nodes.suffix (start := 166) (count := 4) qL03_170 pL03_166

private noncomputable def vL03_162 : Nat :=
  fastBlock! L 11946 47 0 3 162 4 vL03_166

private theorem pL03_162 :
    Nodes.pack ((L.drop 162).take 4) 11946 47 0 3 vL03_166 = vL03_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_162 : Nodes.pack (L.drop 162) 11946 47 0 3 0 = vL03_162 :=
  Nodes.suffix (start := 162) (count := 4) qL03_166 pL03_162

private noncomputable def vL03_158 : Nat :=
  fastBlock! L 11946 47 0 3 158 4 vL03_162

private theorem pL03_158 :
    Nodes.pack ((L.drop 158).take 4) 11946 47 0 3 vL03_162 = vL03_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_158 : Nodes.pack (L.drop 158) 11946 47 0 3 0 = vL03_158 :=
  Nodes.suffix (start := 158) (count := 4) qL03_162 pL03_158

private noncomputable def vL03_154 : Nat :=
  fastBlock! L 11946 47 0 3 154 4 vL03_158

private theorem pL03_154 :
    Nodes.pack ((L.drop 154).take 4) 11946 47 0 3 vL03_158 = vL03_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_154 : Nodes.pack (L.drop 154) 11946 47 0 3 0 = vL03_154 :=
  Nodes.suffix (start := 154) (count := 4) qL03_158 pL03_154

private noncomputable def vL03_150 : Nat :=
  fastBlock! L 11946 47 0 3 150 4 vL03_154

private theorem pL03_150 :
    Nodes.pack ((L.drop 150).take 4) 11946 47 0 3 vL03_154 = vL03_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_150 : Nodes.pack (L.drop 150) 11946 47 0 3 0 = vL03_150 :=
  Nodes.suffix (start := 150) (count := 4) qL03_154 pL03_150

private noncomputable def vL03_146 : Nat :=
  fastBlock! L 11946 47 0 3 146 4 vL03_150

private theorem pL03_146 :
    Nodes.pack ((L.drop 146).take 4) 11946 47 0 3 vL03_150 = vL03_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_146 : Nodes.pack (L.drop 146) 11946 47 0 3 0 = vL03_146 :=
  Nodes.suffix (start := 146) (count := 4) qL03_150 pL03_146

private noncomputable def vL03_142 : Nat :=
  fastBlock! L 11946 47 0 3 142 4 vL03_146

private theorem pL03_142 :
    Nodes.pack ((L.drop 142).take 4) 11946 47 0 3 vL03_146 = vL03_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_142 : Nodes.pack (L.drop 142) 11946 47 0 3 0 = vL03_142 :=
  Nodes.suffix (start := 142) (count := 4) qL03_146 pL03_142

private noncomputable def vL03_138 : Nat :=
  fastBlock! L 11946 47 0 3 138 4 vL03_142

private theorem pL03_138 :
    Nodes.pack ((L.drop 138).take 4) 11946 47 0 3 vL03_142 = vL03_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_138 : Nodes.pack (L.drop 138) 11946 47 0 3 0 = vL03_138 :=
  Nodes.suffix (start := 138) (count := 4) qL03_142 pL03_138

private noncomputable def vL03_134 : Nat :=
  fastBlock! L 11946 47 0 3 134 4 vL03_138

private theorem pL03_134 :
    Nodes.pack ((L.drop 134).take 4) 11946 47 0 3 vL03_138 = vL03_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_134 : Nodes.pack (L.drop 134) 11946 47 0 3 0 = vL03_134 :=
  Nodes.suffix (start := 134) (count := 4) qL03_138 pL03_134

private noncomputable def vL03_130 : Nat :=
  fastBlock! L 11946 47 0 3 130 4 vL03_134

private theorem pL03_130 :
    Nodes.pack ((L.drop 130).take 4) 11946 47 0 3 vL03_134 = vL03_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_130 : Nodes.pack (L.drop 130) 11946 47 0 3 0 = vL03_130 :=
  Nodes.suffix (start := 130) (count := 4) qL03_134 pL03_130

private theorem pL03_126 :
    Nodes.pack ((L.drop 126).take 4) 11946 47 0 3 vL03_130 = vL03_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL03_126 : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126 :=
  Nodes.suffix (start := 126) (count := 4) qL03_130 pL03_126

end Erdos699.Peaks.Eight.Ord0162.P188
