module

public import Erdos699.EightOrd0162Poly188BR1T2PEdges

/-!
# Rows 63 through 125 for form B, table P, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vP12_123 : Nat :=
  fastBlock! P 11946 47 1 2 123 3 vP12_126

private theorem pP12_123 :
    Nodes.pack ((P.drop 123).take 3) 11946 47 1 2 vP12_126 = vP12_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_123 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 123) 11946 47 1 2 0 = vP12_123 :=
  Nodes.suffix (start := 123) (count := 3) next pP12_123

private noncomputable def vP12_119 : Nat :=
  fastBlock! P 11946 47 1 2 119 4 vP12_123

private theorem pP12_119 :
    Nodes.pack ((P.drop 119).take 4) 11946 47 1 2 vP12_123 = vP12_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_119 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 119) 11946 47 1 2 0 = vP12_119 :=
  Nodes.suffix (start := 119) (count := 4) (qP12_123 next) pP12_119

private noncomputable def vP12_115 : Nat :=
  fastBlock! P 11946 47 1 2 115 4 vP12_119

private theorem pP12_115 :
    Nodes.pack ((P.drop 115).take 4) 11946 47 1 2 vP12_119 = vP12_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_115 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 115) 11946 47 1 2 0 = vP12_115 :=
  Nodes.suffix (start := 115) (count := 4) (qP12_119 next) pP12_115

private noncomputable def vP12_111 : Nat :=
  fastBlock! P 11946 47 1 2 111 4 vP12_115

private theorem pP12_111 :
    Nodes.pack ((P.drop 111).take 4) 11946 47 1 2 vP12_115 = vP12_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_111 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 111) 11946 47 1 2 0 = vP12_111 :=
  Nodes.suffix (start := 111) (count := 4) (qP12_115 next) pP12_111

private noncomputable def vP12_107 : Nat :=
  fastBlock! P 11946 47 1 2 107 4 vP12_111

private theorem pP12_107 :
    Nodes.pack ((P.drop 107).take 4) 11946 47 1 2 vP12_111 = vP12_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_107 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 107) 11946 47 1 2 0 = vP12_107 :=
  Nodes.suffix (start := 107) (count := 4) (qP12_111 next) pP12_107

private noncomputable def vP12_103 : Nat :=
  fastBlock! P 11946 47 1 2 103 4 vP12_107

private theorem pP12_103 :
    Nodes.pack ((P.drop 103).take 4) 11946 47 1 2 vP12_107 = vP12_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_103 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 103) 11946 47 1 2 0 = vP12_103 :=
  Nodes.suffix (start := 103) (count := 4) (qP12_107 next) pP12_103

private noncomputable def vP12_99 : Nat :=
  fastBlock! P 11946 47 1 2 99 4 vP12_103

private theorem pP12_99 :
    Nodes.pack ((P.drop 99).take 4) 11946 47 1 2 vP12_103 = vP12_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_99 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 99) 11946 47 1 2 0 = vP12_99 :=
  Nodes.suffix (start := 99) (count := 4) (qP12_103 next) pP12_99

private noncomputable def vP12_95 : Nat :=
  fastBlock! P 11946 47 1 2 95 4 vP12_99

private theorem pP12_95 :
    Nodes.pack ((P.drop 95).take 4) 11946 47 1 2 vP12_99 = vP12_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_95 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 95) 11946 47 1 2 0 = vP12_95 :=
  Nodes.suffix (start := 95) (count := 4) (qP12_99 next) pP12_95

private noncomputable def vP12_91 : Nat :=
  fastBlock! P 11946 47 1 2 91 4 vP12_95

private theorem pP12_91 :
    Nodes.pack ((P.drop 91).take 4) 11946 47 1 2 vP12_95 = vP12_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_91 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 91) 11946 47 1 2 0 = vP12_91 :=
  Nodes.suffix (start := 91) (count := 4) (qP12_95 next) pP12_91

private noncomputable def vP12_87 : Nat :=
  fastBlock! P 11946 47 1 2 87 4 vP12_91

private theorem pP12_87 :
    Nodes.pack ((P.drop 87).take 4) 11946 47 1 2 vP12_91 = vP12_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_87 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 87) 11946 47 1 2 0 = vP12_87 :=
  Nodes.suffix (start := 87) (count := 4) (qP12_91 next) pP12_87

private noncomputable def vP12_83 : Nat :=
  fastBlock! P 11946 47 1 2 83 4 vP12_87

private theorem pP12_83 :
    Nodes.pack ((P.drop 83).take 4) 11946 47 1 2 vP12_87 = vP12_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_83 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 83) 11946 47 1 2 0 = vP12_83 :=
  Nodes.suffix (start := 83) (count := 4) (qP12_87 next) pP12_83

private noncomputable def vP12_79 : Nat :=
  fastBlock! P 11946 47 1 2 79 4 vP12_83

private theorem pP12_79 :
    Nodes.pack ((P.drop 79).take 4) 11946 47 1 2 vP12_83 = vP12_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_79 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 79) 11946 47 1 2 0 = vP12_79 :=
  Nodes.suffix (start := 79) (count := 4) (qP12_83 next) pP12_79

private noncomputable def vP12_75 : Nat :=
  fastBlock! P 11946 47 1 2 75 4 vP12_79

private theorem pP12_75 :
    Nodes.pack ((P.drop 75).take 4) 11946 47 1 2 vP12_79 = vP12_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_75 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 75) 11946 47 1 2 0 = vP12_75 :=
  Nodes.suffix (start := 75) (count := 4) (qP12_79 next) pP12_75

private noncomputable def vP12_71 : Nat :=
  fastBlock! P 11946 47 1 2 71 4 vP12_75

private theorem pP12_71 :
    Nodes.pack ((P.drop 71).take 4) 11946 47 1 2 vP12_75 = vP12_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_71 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 71) 11946 47 1 2 0 = vP12_71 :=
  Nodes.suffix (start := 71) (count := 4) (qP12_75 next) pP12_71

private noncomputable def vP12_67 : Nat :=
  fastBlock! P 11946 47 1 2 67 4 vP12_71

private theorem pP12_67 :
    Nodes.pack ((P.drop 67).take 4) 11946 47 1 2 vP12_71 = vP12_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qP12_67 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 67) 11946 47 1 2 0 = vP12_67 :=
  Nodes.suffix (start := 67) (count := 4) (qP12_71 next) pP12_67

private theorem pP12_63 :
    Nodes.pack ((P.drop 63).take 4) 11946 47 1 2 vP12_67 = vP12_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkP12_63 (next : Nodes.pack (P.drop 126) 11946 47 1 2 0 = vP12_126) : Nodes.pack (P.drop 63) 11946 47 1 2 0 = vP12_63 :=
  Nodes.suffix (start := 63) (count := 4) (qP12_67 next) pP12_63

end Erdos699.Peaks.Eight.Ord0162.P188
