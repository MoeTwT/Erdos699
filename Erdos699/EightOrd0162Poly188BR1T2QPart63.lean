module

public import Erdos699.EightOrd0162Poly188BR1T2QEdges

/-!
# Rows 63 through 125 for form B, table Q, point (1, 2)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ12_123 : Nat :=
  fastBlock! Q 11946 47 1 2 123 3 vQ12_126

private theorem pQ12_123 :
    Nodes.pack ((Q.drop 123).take 3) 11946 47 1 2 vQ12_126 = vQ12_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_123 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 123) 11946 47 1 2 0 = vQ12_123 :=
  Nodes.suffix (start := 123) (count := 3) next pQ12_123

private noncomputable def vQ12_119 : Nat :=
  fastBlock! Q 11946 47 1 2 119 4 vQ12_123

private theorem pQ12_119 :
    Nodes.pack ((Q.drop 119).take 4) 11946 47 1 2 vQ12_123 = vQ12_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_119 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 119) 11946 47 1 2 0 = vQ12_119 :=
  Nodes.suffix (start := 119) (count := 4) (qQ12_123 next) pQ12_119

private noncomputable def vQ12_115 : Nat :=
  fastBlock! Q 11946 47 1 2 115 4 vQ12_119

private theorem pQ12_115 :
    Nodes.pack ((Q.drop 115).take 4) 11946 47 1 2 vQ12_119 = vQ12_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_115 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 115) 11946 47 1 2 0 = vQ12_115 :=
  Nodes.suffix (start := 115) (count := 4) (qQ12_119 next) pQ12_115

private noncomputable def vQ12_111 : Nat :=
  fastBlock! Q 11946 47 1 2 111 4 vQ12_115

private theorem pQ12_111 :
    Nodes.pack ((Q.drop 111).take 4) 11946 47 1 2 vQ12_115 = vQ12_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_111 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 111) 11946 47 1 2 0 = vQ12_111 :=
  Nodes.suffix (start := 111) (count := 4) (qQ12_115 next) pQ12_111

private noncomputable def vQ12_107 : Nat :=
  fastBlock! Q 11946 47 1 2 107 4 vQ12_111

private theorem pQ12_107 :
    Nodes.pack ((Q.drop 107).take 4) 11946 47 1 2 vQ12_111 = vQ12_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_107 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 107) 11946 47 1 2 0 = vQ12_107 :=
  Nodes.suffix (start := 107) (count := 4) (qQ12_111 next) pQ12_107

private noncomputable def vQ12_103 : Nat :=
  fastBlock! Q 11946 47 1 2 103 4 vQ12_107

private theorem pQ12_103 :
    Nodes.pack ((Q.drop 103).take 4) 11946 47 1 2 vQ12_107 = vQ12_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_103 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 103) 11946 47 1 2 0 = vQ12_103 :=
  Nodes.suffix (start := 103) (count := 4) (qQ12_107 next) pQ12_103

private noncomputable def vQ12_99 : Nat :=
  fastBlock! Q 11946 47 1 2 99 4 vQ12_103

private theorem pQ12_99 :
    Nodes.pack ((Q.drop 99).take 4) 11946 47 1 2 vQ12_103 = vQ12_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_99 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 99) 11946 47 1 2 0 = vQ12_99 :=
  Nodes.suffix (start := 99) (count := 4) (qQ12_103 next) pQ12_99

private noncomputable def vQ12_95 : Nat :=
  fastBlock! Q 11946 47 1 2 95 4 vQ12_99

private theorem pQ12_95 :
    Nodes.pack ((Q.drop 95).take 4) 11946 47 1 2 vQ12_99 = vQ12_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_95 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 95) 11946 47 1 2 0 = vQ12_95 :=
  Nodes.suffix (start := 95) (count := 4) (qQ12_99 next) pQ12_95

private noncomputable def vQ12_91 : Nat :=
  fastBlock! Q 11946 47 1 2 91 4 vQ12_95

private theorem pQ12_91 :
    Nodes.pack ((Q.drop 91).take 4) 11946 47 1 2 vQ12_95 = vQ12_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_91 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 91) 11946 47 1 2 0 = vQ12_91 :=
  Nodes.suffix (start := 91) (count := 4) (qQ12_95 next) pQ12_91

private noncomputable def vQ12_87 : Nat :=
  fastBlock! Q 11946 47 1 2 87 4 vQ12_91

private theorem pQ12_87 :
    Nodes.pack ((Q.drop 87).take 4) 11946 47 1 2 vQ12_91 = vQ12_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_87 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 87) 11946 47 1 2 0 = vQ12_87 :=
  Nodes.suffix (start := 87) (count := 4) (qQ12_91 next) pQ12_87

private noncomputable def vQ12_83 : Nat :=
  fastBlock! Q 11946 47 1 2 83 4 vQ12_87

private theorem pQ12_83 :
    Nodes.pack ((Q.drop 83).take 4) 11946 47 1 2 vQ12_87 = vQ12_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_83 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 83) 11946 47 1 2 0 = vQ12_83 :=
  Nodes.suffix (start := 83) (count := 4) (qQ12_87 next) pQ12_83

private noncomputable def vQ12_79 : Nat :=
  fastBlock! Q 11946 47 1 2 79 4 vQ12_83

private theorem pQ12_79 :
    Nodes.pack ((Q.drop 79).take 4) 11946 47 1 2 vQ12_83 = vQ12_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_79 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 79) 11946 47 1 2 0 = vQ12_79 :=
  Nodes.suffix (start := 79) (count := 4) (qQ12_83 next) pQ12_79

private noncomputable def vQ12_75 : Nat :=
  fastBlock! Q 11946 47 1 2 75 4 vQ12_79

private theorem pQ12_75 :
    Nodes.pack ((Q.drop 75).take 4) 11946 47 1 2 vQ12_79 = vQ12_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_75 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 75) 11946 47 1 2 0 = vQ12_75 :=
  Nodes.suffix (start := 75) (count := 4) (qQ12_79 next) pQ12_75

private noncomputable def vQ12_71 : Nat :=
  fastBlock! Q 11946 47 1 2 71 4 vQ12_75

private theorem pQ12_71 :
    Nodes.pack ((Q.drop 71).take 4) 11946 47 1 2 vQ12_75 = vQ12_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_71 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 71) 11946 47 1 2 0 = vQ12_71 :=
  Nodes.suffix (start := 71) (count := 4) (qQ12_75 next) pQ12_71

private noncomputable def vQ12_67 : Nat :=
  fastBlock! Q 11946 47 1 2 67 4 vQ12_71

private theorem pQ12_67 :
    Nodes.pack ((Q.drop 67).take 4) 11946 47 1 2 vQ12_71 = vQ12_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ12_67 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 67) 11946 47 1 2 0 = vQ12_67 :=
  Nodes.suffix (start := 67) (count := 4) (qQ12_71 next) pQ12_67

private theorem pQ12_63 :
    Nodes.pack ((Q.drop 63).take 4) 11946 47 1 2 vQ12_67 = vQ12_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ12_63 (next : Nodes.pack (Q.drop 126) 11946 47 1 2 0 = vQ12_126) : Nodes.pack (Q.drop 63) 11946 47 1 2 0 = vQ12_63 :=
  Nodes.suffix (start := 63) (count := 4) (qQ12_67 next) pQ12_63

end Erdos699.Peaks.Eight.Ord0162.P188
