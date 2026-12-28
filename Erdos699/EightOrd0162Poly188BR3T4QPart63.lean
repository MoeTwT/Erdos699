module

public import Erdos699.EightOrd0162Poly188BR3T4QEdges

/-!
# Rows 63 through 125 for form B, table Q, point (3, 4)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ34_123 : Nat :=
  fastBlock! Q 11946 54 3 4 123 3 vQ34_126

private theorem pQ34_123 :
    Nodes.pack ((Q.drop 123).take 3) 11946 54 3 4 vQ34_126 = vQ34_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_123 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 123) 11946 54 3 4 0 = vQ34_123 :=
  Nodes.suffix (start := 123) (count := 3) next pQ34_123

private noncomputable def vQ34_119 : Nat :=
  fastBlock! Q 11946 54 3 4 119 4 vQ34_123

private theorem pQ34_119 :
    Nodes.pack ((Q.drop 119).take 4) 11946 54 3 4 vQ34_123 = vQ34_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_119 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 119) 11946 54 3 4 0 = vQ34_119 :=
  Nodes.suffix (start := 119) (count := 4) (qQ34_123 next) pQ34_119

private noncomputable def vQ34_115 : Nat :=
  fastBlock! Q 11946 54 3 4 115 4 vQ34_119

private theorem pQ34_115 :
    Nodes.pack ((Q.drop 115).take 4) 11946 54 3 4 vQ34_119 = vQ34_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_115 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 115) 11946 54 3 4 0 = vQ34_115 :=
  Nodes.suffix (start := 115) (count := 4) (qQ34_119 next) pQ34_115

private noncomputable def vQ34_111 : Nat :=
  fastBlock! Q 11946 54 3 4 111 4 vQ34_115

private theorem pQ34_111 :
    Nodes.pack ((Q.drop 111).take 4) 11946 54 3 4 vQ34_115 = vQ34_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_111 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 111) 11946 54 3 4 0 = vQ34_111 :=
  Nodes.suffix (start := 111) (count := 4) (qQ34_115 next) pQ34_111

private noncomputable def vQ34_107 : Nat :=
  fastBlock! Q 11946 54 3 4 107 4 vQ34_111

private theorem pQ34_107 :
    Nodes.pack ((Q.drop 107).take 4) 11946 54 3 4 vQ34_111 = vQ34_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_107 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 107) 11946 54 3 4 0 = vQ34_107 :=
  Nodes.suffix (start := 107) (count := 4) (qQ34_111 next) pQ34_107

private noncomputable def vQ34_103 : Nat :=
  fastBlock! Q 11946 54 3 4 103 4 vQ34_107

private theorem pQ34_103 :
    Nodes.pack ((Q.drop 103).take 4) 11946 54 3 4 vQ34_107 = vQ34_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_103 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 103) 11946 54 3 4 0 = vQ34_103 :=
  Nodes.suffix (start := 103) (count := 4) (qQ34_107 next) pQ34_103

private noncomputable def vQ34_99 : Nat :=
  fastBlock! Q 11946 54 3 4 99 4 vQ34_103

private theorem pQ34_99 :
    Nodes.pack ((Q.drop 99).take 4) 11946 54 3 4 vQ34_103 = vQ34_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_99 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 99) 11946 54 3 4 0 = vQ34_99 :=
  Nodes.suffix (start := 99) (count := 4) (qQ34_103 next) pQ34_99

private noncomputable def vQ34_95 : Nat :=
  fastBlock! Q 11946 54 3 4 95 4 vQ34_99

private theorem pQ34_95 :
    Nodes.pack ((Q.drop 95).take 4) 11946 54 3 4 vQ34_99 = vQ34_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_95 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 95) 11946 54 3 4 0 = vQ34_95 :=
  Nodes.suffix (start := 95) (count := 4) (qQ34_99 next) pQ34_95

private noncomputable def vQ34_91 : Nat :=
  fastBlock! Q 11946 54 3 4 91 4 vQ34_95

private theorem pQ34_91 :
    Nodes.pack ((Q.drop 91).take 4) 11946 54 3 4 vQ34_95 = vQ34_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_91 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 91) 11946 54 3 4 0 = vQ34_91 :=
  Nodes.suffix (start := 91) (count := 4) (qQ34_95 next) pQ34_91

private noncomputable def vQ34_87 : Nat :=
  fastBlock! Q 11946 54 3 4 87 4 vQ34_91

private theorem pQ34_87 :
    Nodes.pack ((Q.drop 87).take 4) 11946 54 3 4 vQ34_91 = vQ34_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_87 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 87) 11946 54 3 4 0 = vQ34_87 :=
  Nodes.suffix (start := 87) (count := 4) (qQ34_91 next) pQ34_87

private noncomputable def vQ34_83 : Nat :=
  fastBlock! Q 11946 54 3 4 83 4 vQ34_87

private theorem pQ34_83 :
    Nodes.pack ((Q.drop 83).take 4) 11946 54 3 4 vQ34_87 = vQ34_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_83 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 83) 11946 54 3 4 0 = vQ34_83 :=
  Nodes.suffix (start := 83) (count := 4) (qQ34_87 next) pQ34_83

private noncomputable def vQ34_79 : Nat :=
  fastBlock! Q 11946 54 3 4 79 4 vQ34_83

private theorem pQ34_79 :
    Nodes.pack ((Q.drop 79).take 4) 11946 54 3 4 vQ34_83 = vQ34_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_79 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 79) 11946 54 3 4 0 = vQ34_79 :=
  Nodes.suffix (start := 79) (count := 4) (qQ34_83 next) pQ34_79

private noncomputable def vQ34_75 : Nat :=
  fastBlock! Q 11946 54 3 4 75 4 vQ34_79

private theorem pQ34_75 :
    Nodes.pack ((Q.drop 75).take 4) 11946 54 3 4 vQ34_79 = vQ34_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_75 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 75) 11946 54 3 4 0 = vQ34_75 :=
  Nodes.suffix (start := 75) (count := 4) (qQ34_79 next) pQ34_75

private noncomputable def vQ34_71 : Nat :=
  fastBlock! Q 11946 54 3 4 71 4 vQ34_75

private theorem pQ34_71 :
    Nodes.pack ((Q.drop 71).take 4) 11946 54 3 4 vQ34_75 = vQ34_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_71 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 71) 11946 54 3 4 0 = vQ34_71 :=
  Nodes.suffix (start := 71) (count := 4) (qQ34_75 next) pQ34_71

private noncomputable def vQ34_67 : Nat :=
  fastBlock! Q 11946 54 3 4 67 4 vQ34_71

private theorem pQ34_67 :
    Nodes.pack ((Q.drop 67).take 4) 11946 54 3 4 vQ34_71 = vQ34_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ34_67 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 67) 11946 54 3 4 0 = vQ34_67 :=
  Nodes.suffix (start := 67) (count := 4) (qQ34_71 next) pQ34_67

private theorem pQ34_63 :
    Nodes.pack ((Q.drop 63).take 4) 11946 54 3 4 vQ34_67 = vQ34_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ34_63 (next : Nodes.pack (Q.drop 126) 11946 54 3 4 0 = vQ34_126) : Nodes.pack (Q.drop 63) 11946 54 3 4 0 = vQ34_63 :=
  Nodes.suffix (start := 63) (count := 4) (qQ34_67 next) pQ34_63

end Erdos699.Peaks.Eight.Ord0162.P188
