module

public import Erdos699.EightOrd0162Poly188AR3T4REdges

/-!
# Rows 63 through 125 for form A, table R, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR34_123 : Nat :=
  fastBlock! R 11946 54 3 4 123 3 vR34_126

private theorem pR34_123 :
    Nodes.pack ((R.drop 123).take 3) 11946 54 3 4 vR34_126 = vR34_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_123 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 123) 11946 54 3 4 0 = vR34_123 :=
  Nodes.suffix (start := 123) (count := 3) next pR34_123

private noncomputable def vR34_119 : Nat :=
  fastBlock! R 11946 54 3 4 119 4 vR34_123

private theorem pR34_119 :
    Nodes.pack ((R.drop 119).take 4) 11946 54 3 4 vR34_123 = vR34_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_119 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 119) 11946 54 3 4 0 = vR34_119 :=
  Nodes.suffix (start := 119) (count := 4) (qR34_123 next) pR34_119

private noncomputable def vR34_115 : Nat :=
  fastBlock! R 11946 54 3 4 115 4 vR34_119

private theorem pR34_115 :
    Nodes.pack ((R.drop 115).take 4) 11946 54 3 4 vR34_119 = vR34_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_115 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 115) 11946 54 3 4 0 = vR34_115 :=
  Nodes.suffix (start := 115) (count := 4) (qR34_119 next) pR34_115

private noncomputable def vR34_111 : Nat :=
  fastBlock! R 11946 54 3 4 111 4 vR34_115

private theorem pR34_111 :
    Nodes.pack ((R.drop 111).take 4) 11946 54 3 4 vR34_115 = vR34_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_111 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 111) 11946 54 3 4 0 = vR34_111 :=
  Nodes.suffix (start := 111) (count := 4) (qR34_115 next) pR34_111

private noncomputable def vR34_107 : Nat :=
  fastBlock! R 11946 54 3 4 107 4 vR34_111

private theorem pR34_107 :
    Nodes.pack ((R.drop 107).take 4) 11946 54 3 4 vR34_111 = vR34_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_107 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 107) 11946 54 3 4 0 = vR34_107 :=
  Nodes.suffix (start := 107) (count := 4) (qR34_111 next) pR34_107

private noncomputable def vR34_103 : Nat :=
  fastBlock! R 11946 54 3 4 103 4 vR34_107

private theorem pR34_103 :
    Nodes.pack ((R.drop 103).take 4) 11946 54 3 4 vR34_107 = vR34_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_103 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 103) 11946 54 3 4 0 = vR34_103 :=
  Nodes.suffix (start := 103) (count := 4) (qR34_107 next) pR34_103

private noncomputable def vR34_99 : Nat :=
  fastBlock! R 11946 54 3 4 99 4 vR34_103

private theorem pR34_99 :
    Nodes.pack ((R.drop 99).take 4) 11946 54 3 4 vR34_103 = vR34_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_99 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 99) 11946 54 3 4 0 = vR34_99 :=
  Nodes.suffix (start := 99) (count := 4) (qR34_103 next) pR34_99

private noncomputable def vR34_95 : Nat :=
  fastBlock! R 11946 54 3 4 95 4 vR34_99

private theorem pR34_95 :
    Nodes.pack ((R.drop 95).take 4) 11946 54 3 4 vR34_99 = vR34_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_95 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 95) 11946 54 3 4 0 = vR34_95 :=
  Nodes.suffix (start := 95) (count := 4) (qR34_99 next) pR34_95

private noncomputable def vR34_91 : Nat :=
  fastBlock! R 11946 54 3 4 91 4 vR34_95

private theorem pR34_91 :
    Nodes.pack ((R.drop 91).take 4) 11946 54 3 4 vR34_95 = vR34_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_91 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 91) 11946 54 3 4 0 = vR34_91 :=
  Nodes.suffix (start := 91) (count := 4) (qR34_95 next) pR34_91

private noncomputable def vR34_87 : Nat :=
  fastBlock! R 11946 54 3 4 87 4 vR34_91

private theorem pR34_87 :
    Nodes.pack ((R.drop 87).take 4) 11946 54 3 4 vR34_91 = vR34_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_87 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 87) 11946 54 3 4 0 = vR34_87 :=
  Nodes.suffix (start := 87) (count := 4) (qR34_91 next) pR34_87

private noncomputable def vR34_83 : Nat :=
  fastBlock! R 11946 54 3 4 83 4 vR34_87

private theorem pR34_83 :
    Nodes.pack ((R.drop 83).take 4) 11946 54 3 4 vR34_87 = vR34_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_83 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 83) 11946 54 3 4 0 = vR34_83 :=
  Nodes.suffix (start := 83) (count := 4) (qR34_87 next) pR34_83

private noncomputable def vR34_79 : Nat :=
  fastBlock! R 11946 54 3 4 79 4 vR34_83

private theorem pR34_79 :
    Nodes.pack ((R.drop 79).take 4) 11946 54 3 4 vR34_83 = vR34_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_79 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 79) 11946 54 3 4 0 = vR34_79 :=
  Nodes.suffix (start := 79) (count := 4) (qR34_83 next) pR34_79

private noncomputable def vR34_75 : Nat :=
  fastBlock! R 11946 54 3 4 75 4 vR34_79

private theorem pR34_75 :
    Nodes.pack ((R.drop 75).take 4) 11946 54 3 4 vR34_79 = vR34_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_75 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 75) 11946 54 3 4 0 = vR34_75 :=
  Nodes.suffix (start := 75) (count := 4) (qR34_79 next) pR34_75

private noncomputable def vR34_71 : Nat :=
  fastBlock! R 11946 54 3 4 71 4 vR34_75

private theorem pR34_71 :
    Nodes.pack ((R.drop 71).take 4) 11946 54 3 4 vR34_75 = vR34_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_71 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 71) 11946 54 3 4 0 = vR34_71 :=
  Nodes.suffix (start := 71) (count := 4) (qR34_75 next) pR34_71

private noncomputable def vR34_67 : Nat :=
  fastBlock! R 11946 54 3 4 67 4 vR34_71

private theorem pR34_67 :
    Nodes.pack ((R.drop 67).take 4) 11946 54 3 4 vR34_71 = vR34_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR34_67 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 67) 11946 54 3 4 0 = vR34_67 :=
  Nodes.suffix (start := 67) (count := 4) (qR34_71 next) pR34_67

private theorem pR34_63 :
    Nodes.pack ((R.drop 63).take 4) 11946 54 3 4 vR34_67 = vR34_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR34_63 (next : Nodes.pack (R.drop 126) 11946 54 3 4 0 = vR34_126) : Nodes.pack (R.drop 63) 11946 54 3 4 0 = vR34_63 :=
  Nodes.suffix (start := 63) (count := 4) (qR34_67 next) pR34_63

end Erdos699.Peaks.Eight.Ord0162.P188
