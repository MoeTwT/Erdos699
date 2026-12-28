module

public import Erdos699.EightOrd0162Poly188AR3T4REdges

/-!
# Rows 126 through 188 for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR34_186 : Nat :=
  fastBlock! R 11946 54 3 4 186 3 0

private theorem qR34_186 : Nodes.pack (R.drop 186) 11946 54 3 4 0 = vR34_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR34_182 : Nat :=
  fastBlock! R 11946 54 3 4 182 4 vR34_186

private theorem pR34_182 :
    Nodes.pack ((R.drop 182).take 4) 11946 54 3 4 vR34_186 = vR34_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_182 : Nodes.pack (R.drop 182) 11946 54 3 4 0 = vR34_182 :=
  Nodes.suffix (start := 182) (count := 4) qR34_186 pR34_182

private noncomputable def vR34_178 : Nat :=
  fastBlock! R 11946 54 3 4 178 4 vR34_182

private theorem pR34_178 :
    Nodes.pack ((R.drop 178).take 4) 11946 54 3 4 vR34_182 = vR34_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_178 : Nodes.pack (R.drop 178) 11946 54 3 4 0 = vR34_178 :=
  Nodes.suffix (start := 178) (count := 4) qR34_182 pR34_178

private noncomputable def vR34_174 : Nat :=
  fastBlock! R 11946 54 3 4 174 4 vR34_178

private theorem pR34_174 :
    Nodes.pack ((R.drop 174).take 4) 11946 54 3 4 vR34_178 = vR34_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_174 : Nodes.pack (R.drop 174) 11946 54 3 4 0 = vR34_174 :=
  Nodes.suffix (start := 174) (count := 4) qR34_178 pR34_174

private noncomputable def vR34_170 : Nat :=
  fastBlock! R 11946 54 3 4 170 4 vR34_174

private theorem pR34_170 :
    Nodes.pack ((R.drop 170).take 4) 11946 54 3 4 vR34_174 = vR34_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_170 : Nodes.pack (R.drop 170) 11946 54 3 4 0 = vR34_170 :=
  Nodes.suffix (start := 170) (count := 4) qR34_174 pR34_170

private noncomputable def vR34_166 : Nat :=
  fastBlock! R 11946 54 3 4 166 4 vR34_170

private theorem pR34_166 :
    Nodes.pack ((R.drop 166).take 4) 11946 54 3 4 vR34_170 = vR34_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_166 : Nodes.pack (R.drop 166) 11946 54 3 4 0 = vR34_166 :=
  Nodes.suffix (start := 166) (count := 4) qR34_170 pR34_166

private noncomputable def vR34_162 : Nat :=
  fastBlock! R 11946 54 3 4 162 4 vR34_166

private theorem pR34_162 :
    Nodes.pack ((R.drop 162).take 4) 11946 54 3 4 vR34_166 = vR34_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_162 : Nodes.pack (R.drop 162) 11946 54 3 4 0 = vR34_162 :=
  Nodes.suffix (start := 162) (count := 4) qR34_166 pR34_162

private noncomputable def vR34_158 : Nat :=
  fastBlock! R 11946 54 3 4 158 4 vR34_162

private theorem pR34_158 :
    Nodes.pack ((R.drop 158).take 4) 11946 54 3 4 vR34_162 = vR34_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_158 : Nodes.pack (R.drop 158) 11946 54 3 4 0 = vR34_158 :=
  Nodes.suffix (start := 158) (count := 4) qR34_162 pR34_158

private noncomputable def vR34_154 : Nat :=
  fastBlock! R 11946 54 3 4 154 4 vR34_158

private theorem pR34_154 :
    Nodes.pack ((R.drop 154).take 4) 11946 54 3 4 vR34_158 = vR34_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_154 : Nodes.pack (R.drop 154) 11946 54 3 4 0 = vR34_154 :=
  Nodes.suffix (start := 154) (count := 4) qR34_158 pR34_154

private noncomputable def vR34_150 : Nat :=
  fastBlock! R 11946 54 3 4 150 4 vR34_154

private theorem pR34_150 :
    Nodes.pack ((R.drop 150).take 4) 11946 54 3 4 vR34_154 = vR34_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_150 : Nodes.pack (R.drop 150) 11946 54 3 4 0 = vR34_150 :=
  Nodes.suffix (start := 150) (count := 4) qR34_154 pR34_150

private noncomputable def vR34_146 : Nat :=
  fastBlock! R 11946 54 3 4 146 4 vR34_150

private theorem pR34_146 :
    Nodes.pack ((R.drop 146).take 4) 11946 54 3 4 vR34_150 = vR34_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_146 : Nodes.pack (R.drop 146) 11946 54 3 4 0 = vR34_146 :=
  Nodes.suffix (start := 146) (count := 4) qR34_150 pR34_146

private noncomputable def vR34_142 : Nat :=
  fastBlock! R 11946 54 3 4 142 4 vR34_146

private theorem pR34_142 :
    Nodes.pack ((R.drop 142).take 4) 11946 54 3 4 vR34_146 = vR34_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_142 : Nodes.pack (R.drop 142) 11946 54 3 4 0 = vR34_142 :=
  Nodes.suffix (start := 142) (count := 4) qR34_146 pR34_142

private noncomputable def vR34_138 : Nat :=
  fastBlock! R 11946 54 3 4 138 4 vR34_142

private theorem pR34_138 :
    Nodes.pack ((R.drop 138).take 4) 11946 54 3 4 vR34_142 = vR34_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_138 : Nodes.pack (R.drop 138) 11946 54 3 4 0 = vR34_138 :=
  Nodes.suffix (start := 138) (count := 4) qR34_142 pR34_138

private noncomputable def vR34_134 : Nat :=
  fastBlock! R 11946 54 3 4 134 4 vR34_138

private theorem pR34_134 :
    Nodes.pack ((R.drop 134).take 4) 11946 54 3 4 vR34_138 = vR34_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_134 : Nodes.pack (R.drop 134) 11946 54 3 4 0 = vR34_134 :=
  Nodes.suffix (start := 134) (count := 4) qR34_138 pR34_134

private noncomputable def vR34_130 : Nat :=
  fastBlock! R 11946 54 3 4 130 4 vR34_134

private theorem pR34_130 :
    Nodes.pack ((R.drop 130).take 4) 11946 54 3 4 vR34_134 = vR34_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_130 : Nodes.pack (R.drop 130) 11946 54 3 4 0 = vR34_130 :=
  Nodes.suffix (start := 130) (count := 4) qR34_134 pR34_130

private theorem pR34_126 :
    Nodes.pack ((R.drop 126).take 4) 11946 54 3 4 vR34_130 = vR34_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR34_126 : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126 :=
  Nodes.suffix (start := 126) (count := 4) qR34_130 pR34_126

end Erdos699.Peaks.Eight.Ord0162.P188
