module

public import Erdos699.EightOrd0162Poly188AR0T3REdges

/-!
# Rows 63 through 125 for form A, table R, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR03_123 : Nat :=
  fastBlock! R 11946 47 0 3 123 3 vR03_126

private theorem pR03_123 :
    Nodes.pack ((R.drop 123).take 3) 11946 47 0 3 vR03_126 = vR03_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_123 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 123) 11946 47 0 3 0 = vR03_123 :=
  Nodes.suffix (start := 123) (count := 3) next pR03_123

private noncomputable def vR03_119 : Nat :=
  fastBlock! R 11946 47 0 3 119 4 vR03_123

private theorem pR03_119 :
    Nodes.pack ((R.drop 119).take 4) 11946 47 0 3 vR03_123 = vR03_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_119 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 119) 11946 47 0 3 0 = vR03_119 :=
  Nodes.suffix (start := 119) (count := 4) (qR03_123 next) pR03_119

private noncomputable def vR03_115 : Nat :=
  fastBlock! R 11946 47 0 3 115 4 vR03_119

private theorem pR03_115 :
    Nodes.pack ((R.drop 115).take 4) 11946 47 0 3 vR03_119 = vR03_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_115 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 115) 11946 47 0 3 0 = vR03_115 :=
  Nodes.suffix (start := 115) (count := 4) (qR03_119 next) pR03_115

private noncomputable def vR03_111 : Nat :=
  fastBlock! R 11946 47 0 3 111 4 vR03_115

private theorem pR03_111 :
    Nodes.pack ((R.drop 111).take 4) 11946 47 0 3 vR03_115 = vR03_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_111 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 111) 11946 47 0 3 0 = vR03_111 :=
  Nodes.suffix (start := 111) (count := 4) (qR03_115 next) pR03_111

private noncomputable def vR03_107 : Nat :=
  fastBlock! R 11946 47 0 3 107 4 vR03_111

private theorem pR03_107 :
    Nodes.pack ((R.drop 107).take 4) 11946 47 0 3 vR03_111 = vR03_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_107 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 107) 11946 47 0 3 0 = vR03_107 :=
  Nodes.suffix (start := 107) (count := 4) (qR03_111 next) pR03_107

private noncomputable def vR03_103 : Nat :=
  fastBlock! R 11946 47 0 3 103 4 vR03_107

private theorem pR03_103 :
    Nodes.pack ((R.drop 103).take 4) 11946 47 0 3 vR03_107 = vR03_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_103 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 103) 11946 47 0 3 0 = vR03_103 :=
  Nodes.suffix (start := 103) (count := 4) (qR03_107 next) pR03_103

private noncomputable def vR03_99 : Nat :=
  fastBlock! R 11946 47 0 3 99 4 vR03_103

private theorem pR03_99 :
    Nodes.pack ((R.drop 99).take 4) 11946 47 0 3 vR03_103 = vR03_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_99 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 99) 11946 47 0 3 0 = vR03_99 :=
  Nodes.suffix (start := 99) (count := 4) (qR03_103 next) pR03_99

private noncomputable def vR03_95 : Nat :=
  fastBlock! R 11946 47 0 3 95 4 vR03_99

private theorem pR03_95 :
    Nodes.pack ((R.drop 95).take 4) 11946 47 0 3 vR03_99 = vR03_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_95 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 95) 11946 47 0 3 0 = vR03_95 :=
  Nodes.suffix (start := 95) (count := 4) (qR03_99 next) pR03_95

private noncomputable def vR03_91 : Nat :=
  fastBlock! R 11946 47 0 3 91 4 vR03_95

private theorem pR03_91 :
    Nodes.pack ((R.drop 91).take 4) 11946 47 0 3 vR03_95 = vR03_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_91 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 91) 11946 47 0 3 0 = vR03_91 :=
  Nodes.suffix (start := 91) (count := 4) (qR03_95 next) pR03_91

private noncomputable def vR03_87 : Nat :=
  fastBlock! R 11946 47 0 3 87 4 vR03_91

private theorem pR03_87 :
    Nodes.pack ((R.drop 87).take 4) 11946 47 0 3 vR03_91 = vR03_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_87 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 87) 11946 47 0 3 0 = vR03_87 :=
  Nodes.suffix (start := 87) (count := 4) (qR03_91 next) pR03_87

private noncomputable def vR03_83 : Nat :=
  fastBlock! R 11946 47 0 3 83 4 vR03_87

private theorem pR03_83 :
    Nodes.pack ((R.drop 83).take 4) 11946 47 0 3 vR03_87 = vR03_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_83 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 83) 11946 47 0 3 0 = vR03_83 :=
  Nodes.suffix (start := 83) (count := 4) (qR03_87 next) pR03_83

private noncomputable def vR03_79 : Nat :=
  fastBlock! R 11946 47 0 3 79 4 vR03_83

private theorem pR03_79 :
    Nodes.pack ((R.drop 79).take 4) 11946 47 0 3 vR03_83 = vR03_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_79 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 79) 11946 47 0 3 0 = vR03_79 :=
  Nodes.suffix (start := 79) (count := 4) (qR03_83 next) pR03_79

private noncomputable def vR03_75 : Nat :=
  fastBlock! R 11946 47 0 3 75 4 vR03_79

private theorem pR03_75 :
    Nodes.pack ((R.drop 75).take 4) 11946 47 0 3 vR03_79 = vR03_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_75 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 75) 11946 47 0 3 0 = vR03_75 :=
  Nodes.suffix (start := 75) (count := 4) (qR03_79 next) pR03_75

private noncomputable def vR03_71 : Nat :=
  fastBlock! R 11946 47 0 3 71 4 vR03_75

private theorem pR03_71 :
    Nodes.pack ((R.drop 71).take 4) 11946 47 0 3 vR03_75 = vR03_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_71 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 71) 11946 47 0 3 0 = vR03_71 :=
  Nodes.suffix (start := 71) (count := 4) (qR03_75 next) pR03_71

private noncomputable def vR03_67 : Nat :=
  fastBlock! R 11946 47 0 3 67 4 vR03_71

private theorem pR03_67 :
    Nodes.pack ((R.drop 67).take 4) 11946 47 0 3 vR03_71 = vR03_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR03_67 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 67) 11946 47 0 3 0 = vR03_67 :=
  Nodes.suffix (start := 67) (count := 4) (qR03_71 next) pR03_67

private theorem pR03_63 :
    Nodes.pack ((R.drop 63).take 4) 11946 47 0 3 vR03_67 = vR03_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR03_63 (next : Nodes.pack (R.drop 126) 11946 47 0 3 0 = vR03_126) : Nodes.pack (R.drop 63) 11946 47 0 3 0 = vR03_63 :=
  Nodes.suffix (start := 63) (count := 4) (qR03_67 next) pR03_63

end Erdos699.Peaks.Eight.Ord0162.P188
