module

public import Erdos699.EightOrd0162Poly188AR0T3REdges

/-!
# Rows 126 through 188 for form A, table R, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR03_186 : Nat :=
  fastBlock! R 11946 47 0 3 186 3 0

private theorem qR03_186 : Nodes.pack (R.drop 186) 11946 47 0 3 0 = vR03_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR03_182 : Nat :=
  fastBlock! R 11946 47 0 3 182 4 vR03_186

private theorem pR03_182 :
    Nodes.pack ((R.drop 182).take 4) 11946 47 0 3 vR03_186 = vR03_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_182 : Nodes.pack (R.drop 182) 11946 47 0 3 0 = vR03_182 :=
  Nodes.suffix (start := 182) (count := 4) qR03_186 pR03_182

private noncomputable def vR03_178 : Nat :=
  fastBlock! R 11946 47 0 3 178 4 vR03_182

private theorem pR03_178 :
    Nodes.pack ((R.drop 178).take 4) 11946 47 0 3 vR03_182 = vR03_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_178 : Nodes.pack (R.drop 178) 11946 47 0 3 0 = vR03_178 :=
  Nodes.suffix (start := 178) (count := 4) qR03_182 pR03_178

private noncomputable def vR03_174 : Nat :=
  fastBlock! R 11946 47 0 3 174 4 vR03_178

private theorem pR03_174 :
    Nodes.pack ((R.drop 174).take 4) 11946 47 0 3 vR03_178 = vR03_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_174 : Nodes.pack (R.drop 174) 11946 47 0 3 0 = vR03_174 :=
  Nodes.suffix (start := 174) (count := 4) qR03_178 pR03_174

private noncomputable def vR03_170 : Nat :=
  fastBlock! R 11946 47 0 3 170 4 vR03_174

private theorem pR03_170 :
    Nodes.pack ((R.drop 170).take 4) 11946 47 0 3 vR03_174 = vR03_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_170 : Nodes.pack (R.drop 170) 11946 47 0 3 0 = vR03_170 :=
  Nodes.suffix (start := 170) (count := 4) qR03_174 pR03_170

private noncomputable def vR03_166 : Nat :=
  fastBlock! R 11946 47 0 3 166 4 vR03_170

private theorem pR03_166 :
    Nodes.pack ((R.drop 166).take 4) 11946 47 0 3 vR03_170 = vR03_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_166 : Nodes.pack (R.drop 166) 11946 47 0 3 0 = vR03_166 :=
  Nodes.suffix (start := 166) (count := 4) qR03_170 pR03_166

private noncomputable def vR03_162 : Nat :=
  fastBlock! R 11946 47 0 3 162 4 vR03_166

private theorem pR03_162 :
    Nodes.pack ((R.drop 162).take 4) 11946 47 0 3 vR03_166 = vR03_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_162 : Nodes.pack (R.drop 162) 11946 47 0 3 0 = vR03_162 :=
  Nodes.suffix (start := 162) (count := 4) qR03_166 pR03_162

private noncomputable def vR03_158 : Nat :=
  fastBlock! R 11946 47 0 3 158 4 vR03_162

private theorem pR03_158 :
    Nodes.pack ((R.drop 158).take 4) 11946 47 0 3 vR03_162 = vR03_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_158 : Nodes.pack (R.drop 158) 11946 47 0 3 0 = vR03_158 :=
  Nodes.suffix (start := 158) (count := 4) qR03_162 pR03_158

private noncomputable def vR03_154 : Nat :=
  fastBlock! R 11946 47 0 3 154 4 vR03_158

private theorem pR03_154 :
    Nodes.pack ((R.drop 154).take 4) 11946 47 0 3 vR03_158 = vR03_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_154 : Nodes.pack (R.drop 154) 11946 47 0 3 0 = vR03_154 :=
  Nodes.suffix (start := 154) (count := 4) qR03_158 pR03_154

private noncomputable def vR03_150 : Nat :=
  fastBlock! R 11946 47 0 3 150 4 vR03_154

private theorem pR03_150 :
    Nodes.pack ((R.drop 150).take 4) 11946 47 0 3 vR03_154 = vR03_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_150 : Nodes.pack (R.drop 150) 11946 47 0 3 0 = vR03_150 :=
  Nodes.suffix (start := 150) (count := 4) qR03_154 pR03_150

private noncomputable def vR03_146 : Nat :=
  fastBlock! R 11946 47 0 3 146 4 vR03_150

private theorem pR03_146 :
    Nodes.pack ((R.drop 146).take 4) 11946 47 0 3 vR03_150 = vR03_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_146 : Nodes.pack (R.drop 146) 11946 47 0 3 0 = vR03_146 :=
  Nodes.suffix (start := 146) (count := 4) qR03_150 pR03_146

private noncomputable def vR03_142 : Nat :=
  fastBlock! R 11946 47 0 3 142 4 vR03_146

private theorem pR03_142 :
    Nodes.pack ((R.drop 142).take 4) 11946 47 0 3 vR03_146 = vR03_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_142 : Nodes.pack (R.drop 142) 11946 47 0 3 0 = vR03_142 :=
  Nodes.suffix (start := 142) (count := 4) qR03_146 pR03_142

private noncomputable def vR03_138 : Nat :=
  fastBlock! R 11946 47 0 3 138 4 vR03_142

private theorem pR03_138 :
    Nodes.pack ((R.drop 138).take 4) 11946 47 0 3 vR03_142 = vR03_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_138 : Nodes.pack (R.drop 138) 11946 47 0 3 0 = vR03_138 :=
  Nodes.suffix (start := 138) (count := 4) qR03_142 pR03_138

private noncomputable def vR03_134 : Nat :=
  fastBlock! R 11946 47 0 3 134 4 vR03_138

private theorem pR03_134 :
    Nodes.pack ((R.drop 134).take 4) 11946 47 0 3 vR03_138 = vR03_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_134 : Nodes.pack (R.drop 134) 11946 47 0 3 0 = vR03_134 :=
  Nodes.suffix (start := 134) (count := 4) qR03_138 pR03_134

private noncomputable def vR03_130 : Nat :=
  fastBlock! R 11946 47 0 3 130 4 vR03_134

private theorem pR03_130 :
    Nodes.pack ((R.drop 130).take 4) 11946 47 0 3 vR03_134 = vR03_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_130 : Nodes.pack (R.drop 130) 11946 47 0 3 0 = vR03_130 :=
  Nodes.suffix (start := 130) (count := 4) qR03_134 pR03_130

private theorem pR03_126 :
    Nodes.pack ((R.drop 126).take 4) 11946 47 0 3 vR03_130 = vR03_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR03_126 : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126 :=
  Nodes.suffix (start := 126) (count := 4) qR03_130 pR03_126

end Erdos699.Peaks.Eight.Ord0162.P188
