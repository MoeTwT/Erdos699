module

public import Erdos699.EightOrd0162Poly188BR1T2PEdges

/-!
# Rows 126 through 188 for form B, table P, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP12_186 : Nat :=
  fastBlock! P 11946 47 1 2 186 3 0

private theorem qP12_186 : Nodes.pack (P.drop 186) 11946 47 1 2 0 = vP12_186 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private noncomputable def vP12_182 : Nat :=
  fastBlock! P 11946 47 1 2 182 4 vP12_186

private theorem pP12_182 :
    Nodes.pack ((P.drop 182).take 4) 11946 47 1 2 vP12_186 = vP12_182 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_182 : Nodes.pack (P.drop 182) 11946 47 1 2 0 = vP12_182 :=
  Nodes.suffix (start := 182) (count := 4) qP12_186 pP12_182

private noncomputable def vP12_178 : Nat :=
  fastBlock! P 11946 47 1 2 178 4 vP12_182

private theorem pP12_178 :
    Nodes.pack ((P.drop 178).take 4) 11946 47 1 2 vP12_182 = vP12_178 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_178 : Nodes.pack (P.drop 178) 11946 47 1 2 0 = vP12_178 :=
  Nodes.suffix (start := 178) (count := 4) qP12_182 pP12_178

private noncomputable def vP12_174 : Nat :=
  fastBlock! P 11946 47 1 2 174 4 vP12_178

private theorem pP12_174 :
    Nodes.pack ((P.drop 174).take 4) 11946 47 1 2 vP12_178 = vP12_174 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_174 : Nodes.pack (P.drop 174) 11946 47 1 2 0 = vP12_174 :=
  Nodes.suffix (start := 174) (count := 4) qP12_178 pP12_174

private noncomputable def vP12_170 : Nat :=
  fastBlock! P 11946 47 1 2 170 4 vP12_174

private theorem pP12_170 :
    Nodes.pack ((P.drop 170).take 4) 11946 47 1 2 vP12_174 = vP12_170 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_170 : Nodes.pack (P.drop 170) 11946 47 1 2 0 = vP12_170 :=
  Nodes.suffix (start := 170) (count := 4) qP12_174 pP12_170

private noncomputable def vP12_166 : Nat :=
  fastBlock! P 11946 47 1 2 166 4 vP12_170

private theorem pP12_166 :
    Nodes.pack ((P.drop 166).take 4) 11946 47 1 2 vP12_170 = vP12_166 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_166 : Nodes.pack (P.drop 166) 11946 47 1 2 0 = vP12_166 :=
  Nodes.suffix (start := 166) (count := 4) qP12_170 pP12_166

private noncomputable def vP12_162 : Nat :=
  fastBlock! P 11946 47 1 2 162 4 vP12_166

private theorem pP12_162 :
    Nodes.pack ((P.drop 162).take 4) 11946 47 1 2 vP12_166 = vP12_162 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_162 : Nodes.pack (P.drop 162) 11946 47 1 2 0 = vP12_162 :=
  Nodes.suffix (start := 162) (count := 4) qP12_166 pP12_162

private noncomputable def vP12_158 : Nat :=
  fastBlock! P 11946 47 1 2 158 4 vP12_162

private theorem pP12_158 :
    Nodes.pack ((P.drop 158).take 4) 11946 47 1 2 vP12_162 = vP12_158 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_158 : Nodes.pack (P.drop 158) 11946 47 1 2 0 = vP12_158 :=
  Nodes.suffix (start := 158) (count := 4) qP12_162 pP12_158

private noncomputable def vP12_154 : Nat :=
  fastBlock! P 11946 47 1 2 154 4 vP12_158

private theorem pP12_154 :
    Nodes.pack ((P.drop 154).take 4) 11946 47 1 2 vP12_158 = vP12_154 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_154 : Nodes.pack (P.drop 154) 11946 47 1 2 0 = vP12_154 :=
  Nodes.suffix (start := 154) (count := 4) qP12_158 pP12_154

private noncomputable def vP12_150 : Nat :=
  fastBlock! P 11946 47 1 2 150 4 vP12_154

private theorem pP12_150 :
    Nodes.pack ((P.drop 150).take 4) 11946 47 1 2 vP12_154 = vP12_150 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_150 : Nodes.pack (P.drop 150) 11946 47 1 2 0 = vP12_150 :=
  Nodes.suffix (start := 150) (count := 4) qP12_154 pP12_150

private noncomputable def vP12_146 : Nat :=
  fastBlock! P 11946 47 1 2 146 4 vP12_150

private theorem pP12_146 :
    Nodes.pack ((P.drop 146).take 4) 11946 47 1 2 vP12_150 = vP12_146 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_146 : Nodes.pack (P.drop 146) 11946 47 1 2 0 = vP12_146 :=
  Nodes.suffix (start := 146) (count := 4) qP12_150 pP12_146

private noncomputable def vP12_142 : Nat :=
  fastBlock! P 11946 47 1 2 142 4 vP12_146

private theorem pP12_142 :
    Nodes.pack ((P.drop 142).take 4) 11946 47 1 2 vP12_146 = vP12_142 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_142 : Nodes.pack (P.drop 142) 11946 47 1 2 0 = vP12_142 :=
  Nodes.suffix (start := 142) (count := 4) qP12_146 pP12_142

private noncomputable def vP12_138 : Nat :=
  fastBlock! P 11946 47 1 2 138 4 vP12_142

private theorem pP12_138 :
    Nodes.pack ((P.drop 138).take 4) 11946 47 1 2 vP12_142 = vP12_138 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_138 : Nodes.pack (P.drop 138) 11946 47 1 2 0 = vP12_138 :=
  Nodes.suffix (start := 138) (count := 4) qP12_142 pP12_138

private noncomputable def vP12_134 : Nat :=
  fastBlock! P 11946 47 1 2 134 4 vP12_138

private theorem pP12_134 :
    Nodes.pack ((P.drop 134).take 4) 11946 47 1 2 vP12_138 = vP12_134 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_134 : Nodes.pack (P.drop 134) 11946 47 1 2 0 = vP12_134 :=
  Nodes.suffix (start := 134) (count := 4) qP12_138 pP12_134

private noncomputable def vP12_130 : Nat :=
  fastBlock! P 11946 47 1 2 130 4 vP12_134

private theorem pP12_130 :
    Nodes.pack ((P.drop 130).take 4) 11946 47 1 2 vP12_134 = vP12_130 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_130 : Nodes.pack (P.drop 130) 11946 47 1 2 0 = vP12_130 :=
  Nodes.suffix (start := 130) (count := 4) qP12_134 pP12_130

private theorem pP12_126 :
    Nodes.pack ((P.drop 126).take 4) 11946 47 1 2 vP12_130 = vP12_126 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP12_126 : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126 :=
  Nodes.suffix (start := 126) (count := 4) qP12_130 pP12_126

end Erdos699.Peaks.Eight.Ord0162.P188
