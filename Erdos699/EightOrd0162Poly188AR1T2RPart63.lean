module

public import Erdos699.EightOrd0162Poly188AR1T2REdges

/-!
# Rows 63 through 125 for form A, table R, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vR12_123 : Nat :=
  fastBlock! R 11946 47 1 2 123 3 vR12_126

private theorem pR12_123 :
    Nodes.pack ((R.drop 123).take 3) 11946 47 1 2 vR12_126 = vR12_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_123 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 123) 11946 47 1 2 0 = vR12_123 :=
  Nodes.suffix (start := 123) (count := 3) next pR12_123

private noncomputable def vR12_119 : Nat :=
  fastBlock! R 11946 47 1 2 119 4 vR12_123

private theorem pR12_119 :
    Nodes.pack ((R.drop 119).take 4) 11946 47 1 2 vR12_123 = vR12_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_119 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 119) 11946 47 1 2 0 = vR12_119 :=
  Nodes.suffix (start := 119) (count := 4) (qR12_123 next) pR12_119

private noncomputable def vR12_115 : Nat :=
  fastBlock! R 11946 47 1 2 115 4 vR12_119

private theorem pR12_115 :
    Nodes.pack ((R.drop 115).take 4) 11946 47 1 2 vR12_119 = vR12_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_115 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 115) 11946 47 1 2 0 = vR12_115 :=
  Nodes.suffix (start := 115) (count := 4) (qR12_119 next) pR12_115

private noncomputable def vR12_111 : Nat :=
  fastBlock! R 11946 47 1 2 111 4 vR12_115

private theorem pR12_111 :
    Nodes.pack ((R.drop 111).take 4) 11946 47 1 2 vR12_115 = vR12_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_111 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 111) 11946 47 1 2 0 = vR12_111 :=
  Nodes.suffix (start := 111) (count := 4) (qR12_115 next) pR12_111

private noncomputable def vR12_107 : Nat :=
  fastBlock! R 11946 47 1 2 107 4 vR12_111

private theorem pR12_107 :
    Nodes.pack ((R.drop 107).take 4) 11946 47 1 2 vR12_111 = vR12_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_107 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 107) 11946 47 1 2 0 = vR12_107 :=
  Nodes.suffix (start := 107) (count := 4) (qR12_111 next) pR12_107

private noncomputable def vR12_103 : Nat :=
  fastBlock! R 11946 47 1 2 103 4 vR12_107

private theorem pR12_103 :
    Nodes.pack ((R.drop 103).take 4) 11946 47 1 2 vR12_107 = vR12_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_103 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 103) 11946 47 1 2 0 = vR12_103 :=
  Nodes.suffix (start := 103) (count := 4) (qR12_107 next) pR12_103

private noncomputable def vR12_99 : Nat :=
  fastBlock! R 11946 47 1 2 99 4 vR12_103

private theorem pR12_99 :
    Nodes.pack ((R.drop 99).take 4) 11946 47 1 2 vR12_103 = vR12_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_99 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 99) 11946 47 1 2 0 = vR12_99 :=
  Nodes.suffix (start := 99) (count := 4) (qR12_103 next) pR12_99

private noncomputable def vR12_95 : Nat :=
  fastBlock! R 11946 47 1 2 95 4 vR12_99

private theorem pR12_95 :
    Nodes.pack ((R.drop 95).take 4) 11946 47 1 2 vR12_99 = vR12_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_95 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 95) 11946 47 1 2 0 = vR12_95 :=
  Nodes.suffix (start := 95) (count := 4) (qR12_99 next) pR12_95

private noncomputable def vR12_91 : Nat :=
  fastBlock! R 11946 47 1 2 91 4 vR12_95

private theorem pR12_91 :
    Nodes.pack ((R.drop 91).take 4) 11946 47 1 2 vR12_95 = vR12_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_91 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 91) 11946 47 1 2 0 = vR12_91 :=
  Nodes.suffix (start := 91) (count := 4) (qR12_95 next) pR12_91

private noncomputable def vR12_87 : Nat :=
  fastBlock! R 11946 47 1 2 87 4 vR12_91

private theorem pR12_87 :
    Nodes.pack ((R.drop 87).take 4) 11946 47 1 2 vR12_91 = vR12_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_87 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 87) 11946 47 1 2 0 = vR12_87 :=
  Nodes.suffix (start := 87) (count := 4) (qR12_91 next) pR12_87

private noncomputable def vR12_83 : Nat :=
  fastBlock! R 11946 47 1 2 83 4 vR12_87

private theorem pR12_83 :
    Nodes.pack ((R.drop 83).take 4) 11946 47 1 2 vR12_87 = vR12_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_83 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 83) 11946 47 1 2 0 = vR12_83 :=
  Nodes.suffix (start := 83) (count := 4) (qR12_87 next) pR12_83

private noncomputable def vR12_79 : Nat :=
  fastBlock! R 11946 47 1 2 79 4 vR12_83

private theorem pR12_79 :
    Nodes.pack ((R.drop 79).take 4) 11946 47 1 2 vR12_83 = vR12_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_79 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 79) 11946 47 1 2 0 = vR12_79 :=
  Nodes.suffix (start := 79) (count := 4) (qR12_83 next) pR12_79

private noncomputable def vR12_75 : Nat :=
  fastBlock! R 11946 47 1 2 75 4 vR12_79

private theorem pR12_75 :
    Nodes.pack ((R.drop 75).take 4) 11946 47 1 2 vR12_79 = vR12_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_75 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 75) 11946 47 1 2 0 = vR12_75 :=
  Nodes.suffix (start := 75) (count := 4) (qR12_79 next) pR12_75

private noncomputable def vR12_71 : Nat :=
  fastBlock! R 11946 47 1 2 71 4 vR12_75

private theorem pR12_71 :
    Nodes.pack ((R.drop 71).take 4) 11946 47 1 2 vR12_75 = vR12_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_71 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 71) 11946 47 1 2 0 = vR12_71 :=
  Nodes.suffix (start := 71) (count := 4) (qR12_75 next) pR12_71

private noncomputable def vR12_67 : Nat :=
  fastBlock! R 11946 47 1 2 67 4 vR12_71

private theorem pR12_67 :
    Nodes.pack ((R.drop 67).take 4) 11946 47 1 2 vR12_71 = vR12_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qR12_67 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 67) 11946 47 1 2 0 = vR12_67 :=
  Nodes.suffix (start := 67) (count := 4) (qR12_71 next) pR12_67

private theorem pR12_63 :
    Nodes.pack ((R.drop 63).take 4) 11946 47 1 2 vR12_67 = vR12_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkR12_63 (next : Nodes.pack (R.drop 126) 11946 47 1 2 0 = vR12_126) : Nodes.pack (R.drop 63) 11946 47 1 2 0 = vR12_63 :=
  Nodes.suffix (start := 63) (count := 4) (qR12_67 next) pR12_63

end Erdos699.Peaks.Eight.Ord0162.P188
