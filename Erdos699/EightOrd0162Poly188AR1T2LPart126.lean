module

public import Erdos699.EightOrd0162Poly188AR1T2LEdges

/-!
# Rows 126 through 188 for form A, table L, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL12_186 : Nat :=
  fastBlock! L 11946 47 1 2 186 3 0

private theorem qL12_186 : Nodes.pack (L.drop 186) 11946 47 1 2 0 = vL12_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vL12_182 : Nat :=
  fastBlock! L 11946 47 1 2 182 4 vL12_186

private theorem pL12_182 :
    Nodes.pack ((L.drop 182).take 4) 11946 47 1 2 vL12_186 = vL12_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_182 : Nodes.pack (L.drop 182) 11946 47 1 2 0 = vL12_182 :=
  Nodes.suffix (start := 182) (count := 4) qL12_186 pL12_182

private noncomputable def vL12_178 : Nat :=
  fastBlock! L 11946 47 1 2 178 4 vL12_182

private theorem pL12_178 :
    Nodes.pack ((L.drop 178).take 4) 11946 47 1 2 vL12_182 = vL12_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_178 : Nodes.pack (L.drop 178) 11946 47 1 2 0 = vL12_178 :=
  Nodes.suffix (start := 178) (count := 4) qL12_182 pL12_178

private noncomputable def vL12_174 : Nat :=
  fastBlock! L 11946 47 1 2 174 4 vL12_178

private theorem pL12_174 :
    Nodes.pack ((L.drop 174).take 4) 11946 47 1 2 vL12_178 = vL12_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_174 : Nodes.pack (L.drop 174) 11946 47 1 2 0 = vL12_174 :=
  Nodes.suffix (start := 174) (count := 4) qL12_178 pL12_174

private noncomputable def vL12_170 : Nat :=
  fastBlock! L 11946 47 1 2 170 4 vL12_174

private theorem pL12_170 :
    Nodes.pack ((L.drop 170).take 4) 11946 47 1 2 vL12_174 = vL12_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_170 : Nodes.pack (L.drop 170) 11946 47 1 2 0 = vL12_170 :=
  Nodes.suffix (start := 170) (count := 4) qL12_174 pL12_170

private noncomputable def vL12_166 : Nat :=
  fastBlock! L 11946 47 1 2 166 4 vL12_170

private theorem pL12_166 :
    Nodes.pack ((L.drop 166).take 4) 11946 47 1 2 vL12_170 = vL12_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_166 : Nodes.pack (L.drop 166) 11946 47 1 2 0 = vL12_166 :=
  Nodes.suffix (start := 166) (count := 4) qL12_170 pL12_166

private noncomputable def vL12_162 : Nat :=
  fastBlock! L 11946 47 1 2 162 4 vL12_166

private theorem pL12_162 :
    Nodes.pack ((L.drop 162).take 4) 11946 47 1 2 vL12_166 = vL12_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_162 : Nodes.pack (L.drop 162) 11946 47 1 2 0 = vL12_162 :=
  Nodes.suffix (start := 162) (count := 4) qL12_166 pL12_162

private noncomputable def vL12_158 : Nat :=
  fastBlock! L 11946 47 1 2 158 4 vL12_162

private theorem pL12_158 :
    Nodes.pack ((L.drop 158).take 4) 11946 47 1 2 vL12_162 = vL12_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_158 : Nodes.pack (L.drop 158) 11946 47 1 2 0 = vL12_158 :=
  Nodes.suffix (start := 158) (count := 4) qL12_162 pL12_158

private noncomputable def vL12_154 : Nat :=
  fastBlock! L 11946 47 1 2 154 4 vL12_158

private theorem pL12_154 :
    Nodes.pack ((L.drop 154).take 4) 11946 47 1 2 vL12_158 = vL12_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_154 : Nodes.pack (L.drop 154) 11946 47 1 2 0 = vL12_154 :=
  Nodes.suffix (start := 154) (count := 4) qL12_158 pL12_154

private noncomputable def vL12_150 : Nat :=
  fastBlock! L 11946 47 1 2 150 4 vL12_154

private theorem pL12_150 :
    Nodes.pack ((L.drop 150).take 4) 11946 47 1 2 vL12_154 = vL12_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_150 : Nodes.pack (L.drop 150) 11946 47 1 2 0 = vL12_150 :=
  Nodes.suffix (start := 150) (count := 4) qL12_154 pL12_150

private noncomputable def vL12_146 : Nat :=
  fastBlock! L 11946 47 1 2 146 4 vL12_150

private theorem pL12_146 :
    Nodes.pack ((L.drop 146).take 4) 11946 47 1 2 vL12_150 = vL12_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_146 : Nodes.pack (L.drop 146) 11946 47 1 2 0 = vL12_146 :=
  Nodes.suffix (start := 146) (count := 4) qL12_150 pL12_146

private noncomputable def vL12_142 : Nat :=
  fastBlock! L 11946 47 1 2 142 4 vL12_146

private theorem pL12_142 :
    Nodes.pack ((L.drop 142).take 4) 11946 47 1 2 vL12_146 = vL12_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_142 : Nodes.pack (L.drop 142) 11946 47 1 2 0 = vL12_142 :=
  Nodes.suffix (start := 142) (count := 4) qL12_146 pL12_142

private noncomputable def vL12_138 : Nat :=
  fastBlock! L 11946 47 1 2 138 4 vL12_142

private theorem pL12_138 :
    Nodes.pack ((L.drop 138).take 4) 11946 47 1 2 vL12_142 = vL12_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_138 : Nodes.pack (L.drop 138) 11946 47 1 2 0 = vL12_138 :=
  Nodes.suffix (start := 138) (count := 4) qL12_142 pL12_138

private noncomputable def vL12_134 : Nat :=
  fastBlock! L 11946 47 1 2 134 4 vL12_138

private theorem pL12_134 :
    Nodes.pack ((L.drop 134).take 4) 11946 47 1 2 vL12_138 = vL12_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_134 : Nodes.pack (L.drop 134) 11946 47 1 2 0 = vL12_134 :=
  Nodes.suffix (start := 134) (count := 4) qL12_138 pL12_134

private noncomputable def vL12_130 : Nat :=
  fastBlock! L 11946 47 1 2 130 4 vL12_134

private theorem pL12_130 :
    Nodes.pack ((L.drop 130).take 4) 11946 47 1 2 vL12_134 = vL12_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_130 : Nodes.pack (L.drop 130) 11946 47 1 2 0 = vL12_130 :=
  Nodes.suffix (start := 130) (count := 4) qL12_134 pL12_130

private theorem pL12_126 :
    Nodes.pack ((L.drop 126).take 4) 11946 47 1 2 vL12_130 = vL12_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL12_126 : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126 :=
  Nodes.suffix (start := 126) (count := 4) qL12_130 pL12_126

end Erdos699.Peaks.Eight.Ord0162.P188
