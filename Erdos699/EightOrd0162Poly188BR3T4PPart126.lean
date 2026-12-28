module

public import Erdos699.EightOrd0162Poly188BR3T4PEdges

/-!
# Rows 126 through 188 for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP34_186 : Nat :=
  fastBlock! P 11946 54 3 4 186 3 0

private theorem qP34_186 : Nodes.pack (P.drop 186) 11946 54 3 4 0 = vP34_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP34_182 : Nat :=
  fastBlock! P 11946 54 3 4 182 4 vP34_186

private theorem pP34_182 :
    Nodes.pack ((P.drop 182).take 4) 11946 54 3 4 vP34_186 = vP34_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_182 : Nodes.pack (P.drop 182) 11946 54 3 4 0 = vP34_182 :=
  Nodes.suffix (start := 182) (count := 4) qP34_186 pP34_182

private noncomputable def vP34_178 : Nat :=
  fastBlock! P 11946 54 3 4 178 4 vP34_182

private theorem pP34_178 :
    Nodes.pack ((P.drop 178).take 4) 11946 54 3 4 vP34_182 = vP34_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_178 : Nodes.pack (P.drop 178) 11946 54 3 4 0 = vP34_178 :=
  Nodes.suffix (start := 178) (count := 4) qP34_182 pP34_178

private noncomputable def vP34_174 : Nat :=
  fastBlock! P 11946 54 3 4 174 4 vP34_178

private theorem pP34_174 :
    Nodes.pack ((P.drop 174).take 4) 11946 54 3 4 vP34_178 = vP34_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_174 : Nodes.pack (P.drop 174) 11946 54 3 4 0 = vP34_174 :=
  Nodes.suffix (start := 174) (count := 4) qP34_178 pP34_174

private noncomputable def vP34_170 : Nat :=
  fastBlock! P 11946 54 3 4 170 4 vP34_174

private theorem pP34_170 :
    Nodes.pack ((P.drop 170).take 4) 11946 54 3 4 vP34_174 = vP34_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_170 : Nodes.pack (P.drop 170) 11946 54 3 4 0 = vP34_170 :=
  Nodes.suffix (start := 170) (count := 4) qP34_174 pP34_170

private noncomputable def vP34_166 : Nat :=
  fastBlock! P 11946 54 3 4 166 4 vP34_170

private theorem pP34_166 :
    Nodes.pack ((P.drop 166).take 4) 11946 54 3 4 vP34_170 = vP34_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_166 : Nodes.pack (P.drop 166) 11946 54 3 4 0 = vP34_166 :=
  Nodes.suffix (start := 166) (count := 4) qP34_170 pP34_166

private noncomputable def vP34_162 : Nat :=
  fastBlock! P 11946 54 3 4 162 4 vP34_166

private theorem pP34_162 :
    Nodes.pack ((P.drop 162).take 4) 11946 54 3 4 vP34_166 = vP34_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_162 : Nodes.pack (P.drop 162) 11946 54 3 4 0 = vP34_162 :=
  Nodes.suffix (start := 162) (count := 4) qP34_166 pP34_162

private noncomputable def vP34_158 : Nat :=
  fastBlock! P 11946 54 3 4 158 4 vP34_162

private theorem pP34_158 :
    Nodes.pack ((P.drop 158).take 4) 11946 54 3 4 vP34_162 = vP34_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_158 : Nodes.pack (P.drop 158) 11946 54 3 4 0 = vP34_158 :=
  Nodes.suffix (start := 158) (count := 4) qP34_162 pP34_158

private noncomputable def vP34_154 : Nat :=
  fastBlock! P 11946 54 3 4 154 4 vP34_158

private theorem pP34_154 :
    Nodes.pack ((P.drop 154).take 4) 11946 54 3 4 vP34_158 = vP34_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_154 : Nodes.pack (P.drop 154) 11946 54 3 4 0 = vP34_154 :=
  Nodes.suffix (start := 154) (count := 4) qP34_158 pP34_154

private noncomputable def vP34_150 : Nat :=
  fastBlock! P 11946 54 3 4 150 4 vP34_154

private theorem pP34_150 :
    Nodes.pack ((P.drop 150).take 4) 11946 54 3 4 vP34_154 = vP34_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_150 : Nodes.pack (P.drop 150) 11946 54 3 4 0 = vP34_150 :=
  Nodes.suffix (start := 150) (count := 4) qP34_154 pP34_150

private noncomputable def vP34_146 : Nat :=
  fastBlock! P 11946 54 3 4 146 4 vP34_150

private theorem pP34_146 :
    Nodes.pack ((P.drop 146).take 4) 11946 54 3 4 vP34_150 = vP34_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_146 : Nodes.pack (P.drop 146) 11946 54 3 4 0 = vP34_146 :=
  Nodes.suffix (start := 146) (count := 4) qP34_150 pP34_146

private noncomputable def vP34_142 : Nat :=
  fastBlock! P 11946 54 3 4 142 4 vP34_146

private theorem pP34_142 :
    Nodes.pack ((P.drop 142).take 4) 11946 54 3 4 vP34_146 = vP34_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_142 : Nodes.pack (P.drop 142) 11946 54 3 4 0 = vP34_142 :=
  Nodes.suffix (start := 142) (count := 4) qP34_146 pP34_142

private noncomputable def vP34_138 : Nat :=
  fastBlock! P 11946 54 3 4 138 4 vP34_142

private theorem pP34_138 :
    Nodes.pack ((P.drop 138).take 4) 11946 54 3 4 vP34_142 = vP34_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_138 : Nodes.pack (P.drop 138) 11946 54 3 4 0 = vP34_138 :=
  Nodes.suffix (start := 138) (count := 4) qP34_142 pP34_138

private noncomputable def vP34_134 : Nat :=
  fastBlock! P 11946 54 3 4 134 4 vP34_138

private theorem pP34_134 :
    Nodes.pack ((P.drop 134).take 4) 11946 54 3 4 vP34_138 = vP34_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_134 : Nodes.pack (P.drop 134) 11946 54 3 4 0 = vP34_134 :=
  Nodes.suffix (start := 134) (count := 4) qP34_138 pP34_134

private noncomputable def vP34_130 : Nat :=
  fastBlock! P 11946 54 3 4 130 4 vP34_134

private theorem pP34_130 :
    Nodes.pack ((P.drop 130).take 4) 11946 54 3 4 vP34_134 = vP34_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_130 : Nodes.pack (P.drop 130) 11946 54 3 4 0 = vP34_130 :=
  Nodes.suffix (start := 130) (count := 4) qP34_134 pP34_130

private theorem pP34_126 :
    Nodes.pack ((P.drop 126).take 4) 11946 54 3 4 vP34_130 = vP34_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP34_126 : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126 :=
  Nodes.suffix (start := 126) (count := 4) qP34_130 pP34_126

end Erdos699.Peaks.Eight.Ord0162.P188
