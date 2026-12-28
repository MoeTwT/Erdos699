module

public import Erdos699.EightOrd0162Poly188AR1T2LEdges

/-!
# Rows 63 through 125 for form A, table L, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vL12_123 : Nat :=
  fastBlock! L 11946 47 1 2 123 3 vL12_126

private theorem pL12_123 :
    Nodes.pack ((L.drop 123).take 3) 11946 47 1 2 vL12_126 = vL12_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_123 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 123) 11946 47 1 2 0 = vL12_123 :=
  Nodes.suffix (start := 123) (count := 3) next pL12_123

private noncomputable def vL12_119 : Nat :=
  fastBlock! L 11946 47 1 2 119 4 vL12_123

private theorem pL12_119 :
    Nodes.pack ((L.drop 119).take 4) 11946 47 1 2 vL12_123 = vL12_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_119 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 119) 11946 47 1 2 0 = vL12_119 :=
  Nodes.suffix (start := 119) (count := 4) (qL12_123 next) pL12_119

private noncomputable def vL12_115 : Nat :=
  fastBlock! L 11946 47 1 2 115 4 vL12_119

private theorem pL12_115 :
    Nodes.pack ((L.drop 115).take 4) 11946 47 1 2 vL12_119 = vL12_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_115 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 115) 11946 47 1 2 0 = vL12_115 :=
  Nodes.suffix (start := 115) (count := 4) (qL12_119 next) pL12_115

private noncomputable def vL12_111 : Nat :=
  fastBlock! L 11946 47 1 2 111 4 vL12_115

private theorem pL12_111 :
    Nodes.pack ((L.drop 111).take 4) 11946 47 1 2 vL12_115 = vL12_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_111 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 111) 11946 47 1 2 0 = vL12_111 :=
  Nodes.suffix (start := 111) (count := 4) (qL12_115 next) pL12_111

private noncomputable def vL12_107 : Nat :=
  fastBlock! L 11946 47 1 2 107 4 vL12_111

private theorem pL12_107 :
    Nodes.pack ((L.drop 107).take 4) 11946 47 1 2 vL12_111 = vL12_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_107 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 107) 11946 47 1 2 0 = vL12_107 :=
  Nodes.suffix (start := 107) (count := 4) (qL12_111 next) pL12_107

private noncomputable def vL12_103 : Nat :=
  fastBlock! L 11946 47 1 2 103 4 vL12_107

private theorem pL12_103 :
    Nodes.pack ((L.drop 103).take 4) 11946 47 1 2 vL12_107 = vL12_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_103 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 103) 11946 47 1 2 0 = vL12_103 :=
  Nodes.suffix (start := 103) (count := 4) (qL12_107 next) pL12_103

private noncomputable def vL12_99 : Nat :=
  fastBlock! L 11946 47 1 2 99 4 vL12_103

private theorem pL12_99 :
    Nodes.pack ((L.drop 99).take 4) 11946 47 1 2 vL12_103 = vL12_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_99 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 99) 11946 47 1 2 0 = vL12_99 :=
  Nodes.suffix (start := 99) (count := 4) (qL12_103 next) pL12_99

private noncomputable def vL12_95 : Nat :=
  fastBlock! L 11946 47 1 2 95 4 vL12_99

private theorem pL12_95 :
    Nodes.pack ((L.drop 95).take 4) 11946 47 1 2 vL12_99 = vL12_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_95 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 95) 11946 47 1 2 0 = vL12_95 :=
  Nodes.suffix (start := 95) (count := 4) (qL12_99 next) pL12_95

private noncomputable def vL12_91 : Nat :=
  fastBlock! L 11946 47 1 2 91 4 vL12_95

private theorem pL12_91 :
    Nodes.pack ((L.drop 91).take 4) 11946 47 1 2 vL12_95 = vL12_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_91 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 91) 11946 47 1 2 0 = vL12_91 :=
  Nodes.suffix (start := 91) (count := 4) (qL12_95 next) pL12_91

private noncomputable def vL12_87 : Nat :=
  fastBlock! L 11946 47 1 2 87 4 vL12_91

private theorem pL12_87 :
    Nodes.pack ((L.drop 87).take 4) 11946 47 1 2 vL12_91 = vL12_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_87 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 87) 11946 47 1 2 0 = vL12_87 :=
  Nodes.suffix (start := 87) (count := 4) (qL12_91 next) pL12_87

private noncomputable def vL12_83 : Nat :=
  fastBlock! L 11946 47 1 2 83 4 vL12_87

private theorem pL12_83 :
    Nodes.pack ((L.drop 83).take 4) 11946 47 1 2 vL12_87 = vL12_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_83 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 83) 11946 47 1 2 0 = vL12_83 :=
  Nodes.suffix (start := 83) (count := 4) (qL12_87 next) pL12_83

private noncomputable def vL12_79 : Nat :=
  fastBlock! L 11946 47 1 2 79 4 vL12_83

private theorem pL12_79 :
    Nodes.pack ((L.drop 79).take 4) 11946 47 1 2 vL12_83 = vL12_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_79 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 79) 11946 47 1 2 0 = vL12_79 :=
  Nodes.suffix (start := 79) (count := 4) (qL12_83 next) pL12_79

private noncomputable def vL12_75 : Nat :=
  fastBlock! L 11946 47 1 2 75 4 vL12_79

private theorem pL12_75 :
    Nodes.pack ((L.drop 75).take 4) 11946 47 1 2 vL12_79 = vL12_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_75 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 75) 11946 47 1 2 0 = vL12_75 :=
  Nodes.suffix (start := 75) (count := 4) (qL12_79 next) pL12_75

private noncomputable def vL12_71 : Nat :=
  fastBlock! L 11946 47 1 2 71 4 vL12_75

private theorem pL12_71 :
    Nodes.pack ((L.drop 71).take 4) 11946 47 1 2 vL12_75 = vL12_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_71 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 71) 11946 47 1 2 0 = vL12_71 :=
  Nodes.suffix (start := 71) (count := 4) (qL12_75 next) pL12_71

private noncomputable def vL12_67 : Nat :=
  fastBlock! L 11946 47 1 2 67 4 vL12_71

private theorem pL12_67 :
    Nodes.pack ((L.drop 67).take 4) 11946 47 1 2 vL12_71 = vL12_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qL12_67 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 67) 11946 47 1 2 0 = vL12_67 :=
  Nodes.suffix (start := 67) (count := 4) (qL12_71 next) pL12_67

private theorem pL12_63 :
    Nodes.pack ((L.drop 63).take 4) 11946 47 1 2 vL12_67 = vL12_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkL12_63 (next : Nodes.pack (L.drop 126) 11946 47 1 2 0 = vL12_126) : Nodes.pack (L.drop 63) 11946 47 1 2 0 = vL12_63 :=
  Nodes.suffix (start := 63) (count := 4) (qL12_67 next) pL12_63

end Erdos699.Peaks.Eight.Ord0162.P188
