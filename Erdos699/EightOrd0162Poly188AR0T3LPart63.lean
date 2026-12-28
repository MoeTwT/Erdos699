module

public import Erdos699.EightOrd0162Poly188AR0T3LEdges

/-!
# Rows 63 through 125 for form A, table L, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL03_123 : Nat :=
  fastBlock! L 11946 47 0 3 123 3 vL03_126

private theorem pL03_123 :
    Nodes.pack ((L.drop 123).take 3) 11946 47 0 3 vL03_126 = vL03_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_123 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 123) 11946 47 0 3 0 = vL03_123 :=
  Nodes.suffix (start := 123) (count := 3) next pL03_123

private noncomputable def vL03_119 : Nat :=
  fastBlock! L 11946 47 0 3 119 4 vL03_123

private theorem pL03_119 :
    Nodes.pack ((L.drop 119).take 4) 11946 47 0 3 vL03_123 = vL03_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_119 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 119) 11946 47 0 3 0 = vL03_119 :=
  Nodes.suffix (start := 119) (count := 4) (qL03_123 next) pL03_119

private noncomputable def vL03_115 : Nat :=
  fastBlock! L 11946 47 0 3 115 4 vL03_119

private theorem pL03_115 :
    Nodes.pack ((L.drop 115).take 4) 11946 47 0 3 vL03_119 = vL03_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_115 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 115) 11946 47 0 3 0 = vL03_115 :=
  Nodes.suffix (start := 115) (count := 4) (qL03_119 next) pL03_115

private noncomputable def vL03_111 : Nat :=
  fastBlock! L 11946 47 0 3 111 4 vL03_115

private theorem pL03_111 :
    Nodes.pack ((L.drop 111).take 4) 11946 47 0 3 vL03_115 = vL03_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_111 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 111) 11946 47 0 3 0 = vL03_111 :=
  Nodes.suffix (start := 111) (count := 4) (qL03_115 next) pL03_111

private noncomputable def vL03_107 : Nat :=
  fastBlock! L 11946 47 0 3 107 4 vL03_111

private theorem pL03_107 :
    Nodes.pack ((L.drop 107).take 4) 11946 47 0 3 vL03_111 = vL03_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_107 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 107) 11946 47 0 3 0 = vL03_107 :=
  Nodes.suffix (start := 107) (count := 4) (qL03_111 next) pL03_107

private noncomputable def vL03_103 : Nat :=
  fastBlock! L 11946 47 0 3 103 4 vL03_107

private theorem pL03_103 :
    Nodes.pack ((L.drop 103).take 4) 11946 47 0 3 vL03_107 = vL03_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_103 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 103) 11946 47 0 3 0 = vL03_103 :=
  Nodes.suffix (start := 103) (count := 4) (qL03_107 next) pL03_103

private noncomputable def vL03_99 : Nat :=
  fastBlock! L 11946 47 0 3 99 4 vL03_103

private theorem pL03_99 :
    Nodes.pack ((L.drop 99).take 4) 11946 47 0 3 vL03_103 = vL03_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_99 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 99) 11946 47 0 3 0 = vL03_99 :=
  Nodes.suffix (start := 99) (count := 4) (qL03_103 next) pL03_99

private noncomputable def vL03_95 : Nat :=
  fastBlock! L 11946 47 0 3 95 4 vL03_99

private theorem pL03_95 :
    Nodes.pack ((L.drop 95).take 4) 11946 47 0 3 vL03_99 = vL03_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_95 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 95) 11946 47 0 3 0 = vL03_95 :=
  Nodes.suffix (start := 95) (count := 4) (qL03_99 next) pL03_95

private noncomputable def vL03_91 : Nat :=
  fastBlock! L 11946 47 0 3 91 4 vL03_95

private theorem pL03_91 :
    Nodes.pack ((L.drop 91).take 4) 11946 47 0 3 vL03_95 = vL03_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_91 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 91) 11946 47 0 3 0 = vL03_91 :=
  Nodes.suffix (start := 91) (count := 4) (qL03_95 next) pL03_91

private noncomputable def vL03_87 : Nat :=
  fastBlock! L 11946 47 0 3 87 4 vL03_91

private theorem pL03_87 :
    Nodes.pack ((L.drop 87).take 4) 11946 47 0 3 vL03_91 = vL03_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_87 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 87) 11946 47 0 3 0 = vL03_87 :=
  Nodes.suffix (start := 87) (count := 4) (qL03_91 next) pL03_87

private noncomputable def vL03_83 : Nat :=
  fastBlock! L 11946 47 0 3 83 4 vL03_87

private theorem pL03_83 :
    Nodes.pack ((L.drop 83).take 4) 11946 47 0 3 vL03_87 = vL03_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_83 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 83) 11946 47 0 3 0 = vL03_83 :=
  Nodes.suffix (start := 83) (count := 4) (qL03_87 next) pL03_83

private noncomputable def vL03_79 : Nat :=
  fastBlock! L 11946 47 0 3 79 4 vL03_83

private theorem pL03_79 :
    Nodes.pack ((L.drop 79).take 4) 11946 47 0 3 vL03_83 = vL03_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_79 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 79) 11946 47 0 3 0 = vL03_79 :=
  Nodes.suffix (start := 79) (count := 4) (qL03_83 next) pL03_79

private noncomputable def vL03_75 : Nat :=
  fastBlock! L 11946 47 0 3 75 4 vL03_79

private theorem pL03_75 :
    Nodes.pack ((L.drop 75).take 4) 11946 47 0 3 vL03_79 = vL03_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_75 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 75) 11946 47 0 3 0 = vL03_75 :=
  Nodes.suffix (start := 75) (count := 4) (qL03_79 next) pL03_75

private noncomputable def vL03_71 : Nat :=
  fastBlock! L 11946 47 0 3 71 4 vL03_75

private theorem pL03_71 :
    Nodes.pack ((L.drop 71).take 4) 11946 47 0 3 vL03_75 = vL03_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_71 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 71) 11946 47 0 3 0 = vL03_71 :=
  Nodes.suffix (start := 71) (count := 4) (qL03_75 next) pL03_71

private noncomputable def vL03_67 : Nat :=
  fastBlock! L 11946 47 0 3 67 4 vL03_71

private theorem pL03_67 :
    Nodes.pack ((L.drop 67).take 4) 11946 47 0 3 vL03_71 = vL03_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL03_67 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 67) 11946 47 0 3 0 = vL03_67 :=
  Nodes.suffix (start := 67) (count := 4) (qL03_71 next) pL03_67

private theorem pL03_63 :
    Nodes.pack ((L.drop 63).take 4) 11946 47 0 3 vL03_67 = vL03_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL03_63 (next : Nodes.pack (L.drop 126) 11946 47 0 3 0 = vL03_126) : Nodes.pack (L.drop 63) 11946 47 0 3 0 = vL03_63 :=
  Nodes.suffix (start := 63) (count := 4) (qL03_67 next) pL03_63

end Erdos699.Peaks.Eight.Ord0162.P188
