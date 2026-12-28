module

public import Erdos699.EightOrd0162Poly188BR0T3PEdges

/-!
# Rows 126 through 188 for form B, table P, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP03_186 : Nat :=
  fastBlock! P 11946 47 0 3 186 3 0

private theorem qP03_186 : Nodes.pack (P.drop 186) 11946 47 0 3 0 = vP03_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP03_182 : Nat :=
  fastBlock! P 11946 47 0 3 182 4 vP03_186

private theorem pP03_182 :
    Nodes.pack ((P.drop 182).take 4) 11946 47 0 3 vP03_186 = vP03_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_182 : Nodes.pack (P.drop 182) 11946 47 0 3 0 = vP03_182 :=
  Nodes.suffix (start := 182) (count := 4) qP03_186 pP03_182

private noncomputable def vP03_178 : Nat :=
  fastBlock! P 11946 47 0 3 178 4 vP03_182

private theorem pP03_178 :
    Nodes.pack ((P.drop 178).take 4) 11946 47 0 3 vP03_182 = vP03_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_178 : Nodes.pack (P.drop 178) 11946 47 0 3 0 = vP03_178 :=
  Nodes.suffix (start := 178) (count := 4) qP03_182 pP03_178

private noncomputable def vP03_174 : Nat :=
  fastBlock! P 11946 47 0 3 174 4 vP03_178

private theorem pP03_174 :
    Nodes.pack ((P.drop 174).take 4) 11946 47 0 3 vP03_178 = vP03_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_174 : Nodes.pack (P.drop 174) 11946 47 0 3 0 = vP03_174 :=
  Nodes.suffix (start := 174) (count := 4) qP03_178 pP03_174

private noncomputable def vP03_170 : Nat :=
  fastBlock! P 11946 47 0 3 170 4 vP03_174

private theorem pP03_170 :
    Nodes.pack ((P.drop 170).take 4) 11946 47 0 3 vP03_174 = vP03_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_170 : Nodes.pack (P.drop 170) 11946 47 0 3 0 = vP03_170 :=
  Nodes.suffix (start := 170) (count := 4) qP03_174 pP03_170

private noncomputable def vP03_166 : Nat :=
  fastBlock! P 11946 47 0 3 166 4 vP03_170

private theorem pP03_166 :
    Nodes.pack ((P.drop 166).take 4) 11946 47 0 3 vP03_170 = vP03_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_166 : Nodes.pack (P.drop 166) 11946 47 0 3 0 = vP03_166 :=
  Nodes.suffix (start := 166) (count := 4) qP03_170 pP03_166

private noncomputable def vP03_162 : Nat :=
  fastBlock! P 11946 47 0 3 162 4 vP03_166

private theorem pP03_162 :
    Nodes.pack ((P.drop 162).take 4) 11946 47 0 3 vP03_166 = vP03_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_162 : Nodes.pack (P.drop 162) 11946 47 0 3 0 = vP03_162 :=
  Nodes.suffix (start := 162) (count := 4) qP03_166 pP03_162

private noncomputable def vP03_158 : Nat :=
  fastBlock! P 11946 47 0 3 158 4 vP03_162

private theorem pP03_158 :
    Nodes.pack ((P.drop 158).take 4) 11946 47 0 3 vP03_162 = vP03_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_158 : Nodes.pack (P.drop 158) 11946 47 0 3 0 = vP03_158 :=
  Nodes.suffix (start := 158) (count := 4) qP03_162 pP03_158

private noncomputable def vP03_154 : Nat :=
  fastBlock! P 11946 47 0 3 154 4 vP03_158

private theorem pP03_154 :
    Nodes.pack ((P.drop 154).take 4) 11946 47 0 3 vP03_158 = vP03_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_154 : Nodes.pack (P.drop 154) 11946 47 0 3 0 = vP03_154 :=
  Nodes.suffix (start := 154) (count := 4) qP03_158 pP03_154

private noncomputable def vP03_150 : Nat :=
  fastBlock! P 11946 47 0 3 150 4 vP03_154

private theorem pP03_150 :
    Nodes.pack ((P.drop 150).take 4) 11946 47 0 3 vP03_154 = vP03_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_150 : Nodes.pack (P.drop 150) 11946 47 0 3 0 = vP03_150 :=
  Nodes.suffix (start := 150) (count := 4) qP03_154 pP03_150

private noncomputable def vP03_146 : Nat :=
  fastBlock! P 11946 47 0 3 146 4 vP03_150

private theorem pP03_146 :
    Nodes.pack ((P.drop 146).take 4) 11946 47 0 3 vP03_150 = vP03_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_146 : Nodes.pack (P.drop 146) 11946 47 0 3 0 = vP03_146 :=
  Nodes.suffix (start := 146) (count := 4) qP03_150 pP03_146

private noncomputable def vP03_142 : Nat :=
  fastBlock! P 11946 47 0 3 142 4 vP03_146

private theorem pP03_142 :
    Nodes.pack ((P.drop 142).take 4) 11946 47 0 3 vP03_146 = vP03_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_142 : Nodes.pack (P.drop 142) 11946 47 0 3 0 = vP03_142 :=
  Nodes.suffix (start := 142) (count := 4) qP03_146 pP03_142

private noncomputable def vP03_138 : Nat :=
  fastBlock! P 11946 47 0 3 138 4 vP03_142

private theorem pP03_138 :
    Nodes.pack ((P.drop 138).take 4) 11946 47 0 3 vP03_142 = vP03_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_138 : Nodes.pack (P.drop 138) 11946 47 0 3 0 = vP03_138 :=
  Nodes.suffix (start := 138) (count := 4) qP03_142 pP03_138

private noncomputable def vP03_134 : Nat :=
  fastBlock! P 11946 47 0 3 134 4 vP03_138

private theorem pP03_134 :
    Nodes.pack ((P.drop 134).take 4) 11946 47 0 3 vP03_138 = vP03_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_134 : Nodes.pack (P.drop 134) 11946 47 0 3 0 = vP03_134 :=
  Nodes.suffix (start := 134) (count := 4) qP03_138 pP03_134

private noncomputable def vP03_130 : Nat :=
  fastBlock! P 11946 47 0 3 130 4 vP03_134

private theorem pP03_130 :
    Nodes.pack ((P.drop 130).take 4) 11946 47 0 3 vP03_134 = vP03_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_130 : Nodes.pack (P.drop 130) 11946 47 0 3 0 = vP03_130 :=
  Nodes.suffix (start := 130) (count := 4) qP03_134 pP03_130

private theorem pP03_126 :
    Nodes.pack ((P.drop 126).take 4) 11946 47 0 3 vP03_130 = vP03_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP03_126 : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126 :=
  Nodes.suffix (start := 126) (count := 4) qP03_130 pP03_126

end Erdos699.Peaks.Eight.Ord0162.P188
