module

public import Erdos699.EightOrd0162Poly188BR3T4PEdges

/-!
# Rows 63 through 125 for form B, table P, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP34_123 : Nat :=
  fastBlock! P 11946 54 3 4 123 3 vP34_126

private theorem pP34_123 :
    Nodes.pack ((P.drop 123).take 3) 11946 54 3 4 vP34_126 = vP34_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_123 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 123) 11946 54 3 4 0 = vP34_123 :=
  Nodes.suffix (start := 123) (count := 3) next pP34_123

private noncomputable def vP34_119 : Nat :=
  fastBlock! P 11946 54 3 4 119 4 vP34_123

private theorem pP34_119 :
    Nodes.pack ((P.drop 119).take 4) 11946 54 3 4 vP34_123 = vP34_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_119 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 119) 11946 54 3 4 0 = vP34_119 :=
  Nodes.suffix (start := 119) (count := 4) (qP34_123 next) pP34_119

private noncomputable def vP34_115 : Nat :=
  fastBlock! P 11946 54 3 4 115 4 vP34_119

private theorem pP34_115 :
    Nodes.pack ((P.drop 115).take 4) 11946 54 3 4 vP34_119 = vP34_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_115 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 115) 11946 54 3 4 0 = vP34_115 :=
  Nodes.suffix (start := 115) (count := 4) (qP34_119 next) pP34_115

private noncomputable def vP34_111 : Nat :=
  fastBlock! P 11946 54 3 4 111 4 vP34_115

private theorem pP34_111 :
    Nodes.pack ((P.drop 111).take 4) 11946 54 3 4 vP34_115 = vP34_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_111 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 111) 11946 54 3 4 0 = vP34_111 :=
  Nodes.suffix (start := 111) (count := 4) (qP34_115 next) pP34_111

private noncomputable def vP34_107 : Nat :=
  fastBlock! P 11946 54 3 4 107 4 vP34_111

private theorem pP34_107 :
    Nodes.pack ((P.drop 107).take 4) 11946 54 3 4 vP34_111 = vP34_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_107 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 107) 11946 54 3 4 0 = vP34_107 :=
  Nodes.suffix (start := 107) (count := 4) (qP34_111 next) pP34_107

private noncomputable def vP34_103 : Nat :=
  fastBlock! P 11946 54 3 4 103 4 vP34_107

private theorem pP34_103 :
    Nodes.pack ((P.drop 103).take 4) 11946 54 3 4 vP34_107 = vP34_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_103 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 103) 11946 54 3 4 0 = vP34_103 :=
  Nodes.suffix (start := 103) (count := 4) (qP34_107 next) pP34_103

private noncomputable def vP34_99 : Nat :=
  fastBlock! P 11946 54 3 4 99 4 vP34_103

private theorem pP34_99 :
    Nodes.pack ((P.drop 99).take 4) 11946 54 3 4 vP34_103 = vP34_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_99 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 99) 11946 54 3 4 0 = vP34_99 :=
  Nodes.suffix (start := 99) (count := 4) (qP34_103 next) pP34_99

private noncomputable def vP34_95 : Nat :=
  fastBlock! P 11946 54 3 4 95 4 vP34_99

private theorem pP34_95 :
    Nodes.pack ((P.drop 95).take 4) 11946 54 3 4 vP34_99 = vP34_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_95 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 95) 11946 54 3 4 0 = vP34_95 :=
  Nodes.suffix (start := 95) (count := 4) (qP34_99 next) pP34_95

private noncomputable def vP34_91 : Nat :=
  fastBlock! P 11946 54 3 4 91 4 vP34_95

private theorem pP34_91 :
    Nodes.pack ((P.drop 91).take 4) 11946 54 3 4 vP34_95 = vP34_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_91 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 91) 11946 54 3 4 0 = vP34_91 :=
  Nodes.suffix (start := 91) (count := 4) (qP34_95 next) pP34_91

private noncomputable def vP34_87 : Nat :=
  fastBlock! P 11946 54 3 4 87 4 vP34_91

private theorem pP34_87 :
    Nodes.pack ((P.drop 87).take 4) 11946 54 3 4 vP34_91 = vP34_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_87 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 87) 11946 54 3 4 0 = vP34_87 :=
  Nodes.suffix (start := 87) (count := 4) (qP34_91 next) pP34_87

private noncomputable def vP34_83 : Nat :=
  fastBlock! P 11946 54 3 4 83 4 vP34_87

private theorem pP34_83 :
    Nodes.pack ((P.drop 83).take 4) 11946 54 3 4 vP34_87 = vP34_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_83 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 83) 11946 54 3 4 0 = vP34_83 :=
  Nodes.suffix (start := 83) (count := 4) (qP34_87 next) pP34_83

private noncomputable def vP34_79 : Nat :=
  fastBlock! P 11946 54 3 4 79 4 vP34_83

private theorem pP34_79 :
    Nodes.pack ((P.drop 79).take 4) 11946 54 3 4 vP34_83 = vP34_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_79 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 79) 11946 54 3 4 0 = vP34_79 :=
  Nodes.suffix (start := 79) (count := 4) (qP34_83 next) pP34_79

private noncomputable def vP34_75 : Nat :=
  fastBlock! P 11946 54 3 4 75 4 vP34_79

private theorem pP34_75 :
    Nodes.pack ((P.drop 75).take 4) 11946 54 3 4 vP34_79 = vP34_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_75 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 75) 11946 54 3 4 0 = vP34_75 :=
  Nodes.suffix (start := 75) (count := 4) (qP34_79 next) pP34_75

private noncomputable def vP34_71 : Nat :=
  fastBlock! P 11946 54 3 4 71 4 vP34_75

private theorem pP34_71 :
    Nodes.pack ((P.drop 71).take 4) 11946 54 3 4 vP34_75 = vP34_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_71 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 71) 11946 54 3 4 0 = vP34_71 :=
  Nodes.suffix (start := 71) (count := 4) (qP34_75 next) pP34_71

private noncomputable def vP34_67 : Nat :=
  fastBlock! P 11946 54 3 4 67 4 vP34_71

private theorem pP34_67 :
    Nodes.pack ((P.drop 67).take 4) 11946 54 3 4 vP34_71 = vP34_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP34_67 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 67) 11946 54 3 4 0 = vP34_67 :=
  Nodes.suffix (start := 67) (count := 4) (qP34_71 next) pP34_67

private theorem pP34_63 :
    Nodes.pack ((P.drop 63).take 4) 11946 54 3 4 vP34_67 = vP34_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP34_63 (next : Nodes.pack (P.drop 126) 11946 54 3 4 0 = vP34_126) : Nodes.pack (P.drop 63) 11946 54 3 4 0 = vP34_63 :=
  Nodes.suffix (start := 63) (count := 4) (qP34_67 next) pP34_63

end Erdos699.Peaks.Eight.Ord0162.P188
