module

public import Erdos699.EightOrd0162Poly188AR3T4LEdges

/-!
# Rows 63 through 125 for form A, table L, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL34_123 : Nat :=
  fastBlock! L 11946 54 3 4 123 3 vL34_126

private theorem pL34_123 :
    Nodes.pack ((L.drop 123).take 3) 11946 54 3 4 vL34_126 = vL34_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_123 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 123) 11946 54 3 4 0 = vL34_123 :=
  Nodes.suffix (start := 123) (count := 3) next pL34_123

private noncomputable def vL34_119 : Nat :=
  fastBlock! L 11946 54 3 4 119 4 vL34_123

private theorem pL34_119 :
    Nodes.pack ((L.drop 119).take 4) 11946 54 3 4 vL34_123 = vL34_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_119 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 119) 11946 54 3 4 0 = vL34_119 :=
  Nodes.suffix (start := 119) (count := 4) (qL34_123 next) pL34_119

private noncomputable def vL34_115 : Nat :=
  fastBlock! L 11946 54 3 4 115 4 vL34_119

private theorem pL34_115 :
    Nodes.pack ((L.drop 115).take 4) 11946 54 3 4 vL34_119 = vL34_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_115 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 115) 11946 54 3 4 0 = vL34_115 :=
  Nodes.suffix (start := 115) (count := 4) (qL34_119 next) pL34_115

private noncomputable def vL34_111 : Nat :=
  fastBlock! L 11946 54 3 4 111 4 vL34_115

private theorem pL34_111 :
    Nodes.pack ((L.drop 111).take 4) 11946 54 3 4 vL34_115 = vL34_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_111 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 111) 11946 54 3 4 0 = vL34_111 :=
  Nodes.suffix (start := 111) (count := 4) (qL34_115 next) pL34_111

private noncomputable def vL34_107 : Nat :=
  fastBlock! L 11946 54 3 4 107 4 vL34_111

private theorem pL34_107 :
    Nodes.pack ((L.drop 107).take 4) 11946 54 3 4 vL34_111 = vL34_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_107 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 107) 11946 54 3 4 0 = vL34_107 :=
  Nodes.suffix (start := 107) (count := 4) (qL34_111 next) pL34_107

private noncomputable def vL34_103 : Nat :=
  fastBlock! L 11946 54 3 4 103 4 vL34_107

private theorem pL34_103 :
    Nodes.pack ((L.drop 103).take 4) 11946 54 3 4 vL34_107 = vL34_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_103 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 103) 11946 54 3 4 0 = vL34_103 :=
  Nodes.suffix (start := 103) (count := 4) (qL34_107 next) pL34_103

private noncomputable def vL34_99 : Nat :=
  fastBlock! L 11946 54 3 4 99 4 vL34_103

private theorem pL34_99 :
    Nodes.pack ((L.drop 99).take 4) 11946 54 3 4 vL34_103 = vL34_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_99 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 99) 11946 54 3 4 0 = vL34_99 :=
  Nodes.suffix (start := 99) (count := 4) (qL34_103 next) pL34_99

private noncomputable def vL34_95 : Nat :=
  fastBlock! L 11946 54 3 4 95 4 vL34_99

private theorem pL34_95 :
    Nodes.pack ((L.drop 95).take 4) 11946 54 3 4 vL34_99 = vL34_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_95 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 95) 11946 54 3 4 0 = vL34_95 :=
  Nodes.suffix (start := 95) (count := 4) (qL34_99 next) pL34_95

private noncomputable def vL34_91 : Nat :=
  fastBlock! L 11946 54 3 4 91 4 vL34_95

private theorem pL34_91 :
    Nodes.pack ((L.drop 91).take 4) 11946 54 3 4 vL34_95 = vL34_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_91 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 91) 11946 54 3 4 0 = vL34_91 :=
  Nodes.suffix (start := 91) (count := 4) (qL34_95 next) pL34_91

private noncomputable def vL34_87 : Nat :=
  fastBlock! L 11946 54 3 4 87 4 vL34_91

private theorem pL34_87 :
    Nodes.pack ((L.drop 87).take 4) 11946 54 3 4 vL34_91 = vL34_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_87 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 87) 11946 54 3 4 0 = vL34_87 :=
  Nodes.suffix (start := 87) (count := 4) (qL34_91 next) pL34_87

private noncomputable def vL34_83 : Nat :=
  fastBlock! L 11946 54 3 4 83 4 vL34_87

private theorem pL34_83 :
    Nodes.pack ((L.drop 83).take 4) 11946 54 3 4 vL34_87 = vL34_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_83 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 83) 11946 54 3 4 0 = vL34_83 :=
  Nodes.suffix (start := 83) (count := 4) (qL34_87 next) pL34_83

private noncomputable def vL34_79 : Nat :=
  fastBlock! L 11946 54 3 4 79 4 vL34_83

private theorem pL34_79 :
    Nodes.pack ((L.drop 79).take 4) 11946 54 3 4 vL34_83 = vL34_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_79 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 79) 11946 54 3 4 0 = vL34_79 :=
  Nodes.suffix (start := 79) (count := 4) (qL34_83 next) pL34_79

private noncomputable def vL34_75 : Nat :=
  fastBlock! L 11946 54 3 4 75 4 vL34_79

private theorem pL34_75 :
    Nodes.pack ((L.drop 75).take 4) 11946 54 3 4 vL34_79 = vL34_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_75 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 75) 11946 54 3 4 0 = vL34_75 :=
  Nodes.suffix (start := 75) (count := 4) (qL34_79 next) pL34_75

private noncomputable def vL34_71 : Nat :=
  fastBlock! L 11946 54 3 4 71 4 vL34_75

private theorem pL34_71 :
    Nodes.pack ((L.drop 71).take 4) 11946 54 3 4 vL34_75 = vL34_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_71 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 71) 11946 54 3 4 0 = vL34_71 :=
  Nodes.suffix (start := 71) (count := 4) (qL34_75 next) pL34_71

private noncomputable def vL34_67 : Nat :=
  fastBlock! L 11946 54 3 4 67 4 vL34_71

private theorem pL34_67 :
    Nodes.pack ((L.drop 67).take 4) 11946 54 3 4 vL34_71 = vL34_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL34_67 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 67) 11946 54 3 4 0 = vL34_67 :=
  Nodes.suffix (start := 67) (count := 4) (qL34_71 next) pL34_67

private theorem pL34_63 :
    Nodes.pack ((L.drop 63).take 4) 11946 54 3 4 vL34_67 = vL34_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL34_63 (next : Nodes.pack (L.drop 126) 11946 54 3 4 0 = vL34_126) : Nodes.pack (L.drop 63) 11946 54 3 4 0 = vL34_63 :=
  Nodes.suffix (start := 63) (count := 4) (qL34_67 next) pL34_63

end Erdos699.Peaks.Eight.Ord0162.P188
