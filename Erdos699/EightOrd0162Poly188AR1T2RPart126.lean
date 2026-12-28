module

public import Erdos699.EightOrd0162Poly188AR1T2REdges

/-!
# Rows 126 through 188 for form A, table R, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR12_186 : Nat :=
  fastBlock! R 11946 47 1 2 186 3 0

private theorem qR12_186 : Nodes.pack (R.drop 186) 11946 47 1 2 0 = vR12_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vR12_182 : Nat :=
  fastBlock! R 11946 47 1 2 182 4 vR12_186

private theorem pR12_182 :
    Nodes.pack ((R.drop 182).take 4) 11946 47 1 2 vR12_186 = vR12_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_182 : Nodes.pack (R.drop 182) 11946 47 1 2 0 = vR12_182 :=
  Nodes.suffix (start := 182) (count := 4) qR12_186 pR12_182

private noncomputable def vR12_178 : Nat :=
  fastBlock! R 11946 47 1 2 178 4 vR12_182

private theorem pR12_178 :
    Nodes.pack ((R.drop 178).take 4) 11946 47 1 2 vR12_182 = vR12_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_178 : Nodes.pack (R.drop 178) 11946 47 1 2 0 = vR12_178 :=
  Nodes.suffix (start := 178) (count := 4) qR12_182 pR12_178

private noncomputable def vR12_174 : Nat :=
  fastBlock! R 11946 47 1 2 174 4 vR12_178

private theorem pR12_174 :
    Nodes.pack ((R.drop 174).take 4) 11946 47 1 2 vR12_178 = vR12_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_174 : Nodes.pack (R.drop 174) 11946 47 1 2 0 = vR12_174 :=
  Nodes.suffix (start := 174) (count := 4) qR12_178 pR12_174

private noncomputable def vR12_170 : Nat :=
  fastBlock! R 11946 47 1 2 170 4 vR12_174

private theorem pR12_170 :
    Nodes.pack ((R.drop 170).take 4) 11946 47 1 2 vR12_174 = vR12_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_170 : Nodes.pack (R.drop 170) 11946 47 1 2 0 = vR12_170 :=
  Nodes.suffix (start := 170) (count := 4) qR12_174 pR12_170

private noncomputable def vR12_166 : Nat :=
  fastBlock! R 11946 47 1 2 166 4 vR12_170

private theorem pR12_166 :
    Nodes.pack ((R.drop 166).take 4) 11946 47 1 2 vR12_170 = vR12_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_166 : Nodes.pack (R.drop 166) 11946 47 1 2 0 = vR12_166 :=
  Nodes.suffix (start := 166) (count := 4) qR12_170 pR12_166

private noncomputable def vR12_162 : Nat :=
  fastBlock! R 11946 47 1 2 162 4 vR12_166

private theorem pR12_162 :
    Nodes.pack ((R.drop 162).take 4) 11946 47 1 2 vR12_166 = vR12_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_162 : Nodes.pack (R.drop 162) 11946 47 1 2 0 = vR12_162 :=
  Nodes.suffix (start := 162) (count := 4) qR12_166 pR12_162

private noncomputable def vR12_158 : Nat :=
  fastBlock! R 11946 47 1 2 158 4 vR12_162

private theorem pR12_158 :
    Nodes.pack ((R.drop 158).take 4) 11946 47 1 2 vR12_162 = vR12_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_158 : Nodes.pack (R.drop 158) 11946 47 1 2 0 = vR12_158 :=
  Nodes.suffix (start := 158) (count := 4) qR12_162 pR12_158

private noncomputable def vR12_154 : Nat :=
  fastBlock! R 11946 47 1 2 154 4 vR12_158

private theorem pR12_154 :
    Nodes.pack ((R.drop 154).take 4) 11946 47 1 2 vR12_158 = vR12_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_154 : Nodes.pack (R.drop 154) 11946 47 1 2 0 = vR12_154 :=
  Nodes.suffix (start := 154) (count := 4) qR12_158 pR12_154

private noncomputable def vR12_150 : Nat :=
  fastBlock! R 11946 47 1 2 150 4 vR12_154

private theorem pR12_150 :
    Nodes.pack ((R.drop 150).take 4) 11946 47 1 2 vR12_154 = vR12_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_150 : Nodes.pack (R.drop 150) 11946 47 1 2 0 = vR12_150 :=
  Nodes.suffix (start := 150) (count := 4) qR12_154 pR12_150

private noncomputable def vR12_146 : Nat :=
  fastBlock! R 11946 47 1 2 146 4 vR12_150

private theorem pR12_146 :
    Nodes.pack ((R.drop 146).take 4) 11946 47 1 2 vR12_150 = vR12_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_146 : Nodes.pack (R.drop 146) 11946 47 1 2 0 = vR12_146 :=
  Nodes.suffix (start := 146) (count := 4) qR12_150 pR12_146

private noncomputable def vR12_142 : Nat :=
  fastBlock! R 11946 47 1 2 142 4 vR12_146

private theorem pR12_142 :
    Nodes.pack ((R.drop 142).take 4) 11946 47 1 2 vR12_146 = vR12_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_142 : Nodes.pack (R.drop 142) 11946 47 1 2 0 = vR12_142 :=
  Nodes.suffix (start := 142) (count := 4) qR12_146 pR12_142

private noncomputable def vR12_138 : Nat :=
  fastBlock! R 11946 47 1 2 138 4 vR12_142

private theorem pR12_138 :
    Nodes.pack ((R.drop 138).take 4) 11946 47 1 2 vR12_142 = vR12_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_138 : Nodes.pack (R.drop 138) 11946 47 1 2 0 = vR12_138 :=
  Nodes.suffix (start := 138) (count := 4) qR12_142 pR12_138

private noncomputable def vR12_134 : Nat :=
  fastBlock! R 11946 47 1 2 134 4 vR12_138

private theorem pR12_134 :
    Nodes.pack ((R.drop 134).take 4) 11946 47 1 2 vR12_138 = vR12_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_134 : Nodes.pack (R.drop 134) 11946 47 1 2 0 = vR12_134 :=
  Nodes.suffix (start := 134) (count := 4) qR12_138 pR12_134

private noncomputable def vR12_130 : Nat :=
  fastBlock! R 11946 47 1 2 130 4 vR12_134

private theorem pR12_130 :
    Nodes.pack ((R.drop 130).take 4) 11946 47 1 2 vR12_134 = vR12_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_130 : Nodes.pack (R.drop 130) 11946 47 1 2 0 = vR12_130 :=
  Nodes.suffix (start := 130) (count := 4) qR12_134 pR12_130

private theorem pR12_126 :
    Nodes.pack ((R.drop 126).take 4) 11946 47 1 2 vR12_130 = vR12_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR12_126 : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126 :=
  Nodes.suffix (start := 126) (count := 4) qR12_130 pR12_126

end Erdos699.Peaks.Eight.Ord0162.P188
