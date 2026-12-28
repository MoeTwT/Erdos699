module

public import Erdos699.EightOrd0162Poly188BR0T3PEdges

/-!
# Rows 63 through 125 for form B, table P, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP03_123 : Nat :=
  fastBlock! P 11946 47 0 3 123 3 vP03_126

private theorem pP03_123 :
    Nodes.pack ((P.drop 123).take 3) 11946 47 0 3 vP03_126 = vP03_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_123 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 123) 11946 47 0 3 0 = vP03_123 :=
  Nodes.suffix (start := 123) (count := 3) next pP03_123

private noncomputable def vP03_119 : Nat :=
  fastBlock! P 11946 47 0 3 119 4 vP03_123

private theorem pP03_119 :
    Nodes.pack ((P.drop 119).take 4) 11946 47 0 3 vP03_123 = vP03_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_119 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 119) 11946 47 0 3 0 = vP03_119 :=
  Nodes.suffix (start := 119) (count := 4) (qP03_123 next) pP03_119

private noncomputable def vP03_115 : Nat :=
  fastBlock! P 11946 47 0 3 115 4 vP03_119

private theorem pP03_115 :
    Nodes.pack ((P.drop 115).take 4) 11946 47 0 3 vP03_119 = vP03_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_115 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 115) 11946 47 0 3 0 = vP03_115 :=
  Nodes.suffix (start := 115) (count := 4) (qP03_119 next) pP03_115

private noncomputable def vP03_111 : Nat :=
  fastBlock! P 11946 47 0 3 111 4 vP03_115

private theorem pP03_111 :
    Nodes.pack ((P.drop 111).take 4) 11946 47 0 3 vP03_115 = vP03_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_111 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 111) 11946 47 0 3 0 = vP03_111 :=
  Nodes.suffix (start := 111) (count := 4) (qP03_115 next) pP03_111

private noncomputable def vP03_107 : Nat :=
  fastBlock! P 11946 47 0 3 107 4 vP03_111

private theorem pP03_107 :
    Nodes.pack ((P.drop 107).take 4) 11946 47 0 3 vP03_111 = vP03_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_107 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 107) 11946 47 0 3 0 = vP03_107 :=
  Nodes.suffix (start := 107) (count := 4) (qP03_111 next) pP03_107

private noncomputable def vP03_103 : Nat :=
  fastBlock! P 11946 47 0 3 103 4 vP03_107

private theorem pP03_103 :
    Nodes.pack ((P.drop 103).take 4) 11946 47 0 3 vP03_107 = vP03_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_103 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 103) 11946 47 0 3 0 = vP03_103 :=
  Nodes.suffix (start := 103) (count := 4) (qP03_107 next) pP03_103

private noncomputable def vP03_99 : Nat :=
  fastBlock! P 11946 47 0 3 99 4 vP03_103

private theorem pP03_99 :
    Nodes.pack ((P.drop 99).take 4) 11946 47 0 3 vP03_103 = vP03_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_99 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 99) 11946 47 0 3 0 = vP03_99 :=
  Nodes.suffix (start := 99) (count := 4) (qP03_103 next) pP03_99

private noncomputable def vP03_95 : Nat :=
  fastBlock! P 11946 47 0 3 95 4 vP03_99

private theorem pP03_95 :
    Nodes.pack ((P.drop 95).take 4) 11946 47 0 3 vP03_99 = vP03_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_95 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 95) 11946 47 0 3 0 = vP03_95 :=
  Nodes.suffix (start := 95) (count := 4) (qP03_99 next) pP03_95

private noncomputable def vP03_91 : Nat :=
  fastBlock! P 11946 47 0 3 91 4 vP03_95

private theorem pP03_91 :
    Nodes.pack ((P.drop 91).take 4) 11946 47 0 3 vP03_95 = vP03_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_91 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 91) 11946 47 0 3 0 = vP03_91 :=
  Nodes.suffix (start := 91) (count := 4) (qP03_95 next) pP03_91

private noncomputable def vP03_87 : Nat :=
  fastBlock! P 11946 47 0 3 87 4 vP03_91

private theorem pP03_87 :
    Nodes.pack ((P.drop 87).take 4) 11946 47 0 3 vP03_91 = vP03_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_87 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 87) 11946 47 0 3 0 = vP03_87 :=
  Nodes.suffix (start := 87) (count := 4) (qP03_91 next) pP03_87

private noncomputable def vP03_83 : Nat :=
  fastBlock! P 11946 47 0 3 83 4 vP03_87

private theorem pP03_83 :
    Nodes.pack ((P.drop 83).take 4) 11946 47 0 3 vP03_87 = vP03_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_83 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 83) 11946 47 0 3 0 = vP03_83 :=
  Nodes.suffix (start := 83) (count := 4) (qP03_87 next) pP03_83

private noncomputable def vP03_79 : Nat :=
  fastBlock! P 11946 47 0 3 79 4 vP03_83

private theorem pP03_79 :
    Nodes.pack ((P.drop 79).take 4) 11946 47 0 3 vP03_83 = vP03_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_79 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 79) 11946 47 0 3 0 = vP03_79 :=
  Nodes.suffix (start := 79) (count := 4) (qP03_83 next) pP03_79

private noncomputable def vP03_75 : Nat :=
  fastBlock! P 11946 47 0 3 75 4 vP03_79

private theorem pP03_75 :
    Nodes.pack ((P.drop 75).take 4) 11946 47 0 3 vP03_79 = vP03_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_75 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 75) 11946 47 0 3 0 = vP03_75 :=
  Nodes.suffix (start := 75) (count := 4) (qP03_79 next) pP03_75

private noncomputable def vP03_71 : Nat :=
  fastBlock! P 11946 47 0 3 71 4 vP03_75

private theorem pP03_71 :
    Nodes.pack ((P.drop 71).take 4) 11946 47 0 3 vP03_75 = vP03_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_71 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 71) 11946 47 0 3 0 = vP03_71 :=
  Nodes.suffix (start := 71) (count := 4) (qP03_75 next) pP03_71

private noncomputable def vP03_67 : Nat :=
  fastBlock! P 11946 47 0 3 67 4 vP03_71

private theorem pP03_67 :
    Nodes.pack ((P.drop 67).take 4) 11946 47 0 3 vP03_71 = vP03_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP03_67 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 67) 11946 47 0 3 0 = vP03_67 :=
  Nodes.suffix (start := 67) (count := 4) (qP03_71 next) pP03_67

private theorem pP03_63 :
    Nodes.pack ((P.drop 63).take 4) 11946 47 0 3 vP03_67 = vP03_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP03_63 (next : Nodes.pack (P.drop 126) 11946 47 0 3 0 = vP03_126) : Nodes.pack (P.drop 63) 11946 47 0 3 0 = vP03_63 :=
  Nodes.suffix (start := 63) (count := 4) (qP03_67 next) pP03_63

end Erdos699.Peaks.Eight.Ord0162.P188
