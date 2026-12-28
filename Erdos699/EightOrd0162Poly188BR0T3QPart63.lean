module

public import Erdos699.EightOrd0162Poly188BR0T3QEdges

/-!
# Rows 63 through 125 for form B, table Q, point (0, 3)
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Ord0162.P188
open Erdos699.Peaks.Eight.Symmetric

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000000

private noncomputable def vQ03_123 : Nat :=
  fastBlock! Q 11946 47 0 3 123 3 vQ03_126

private theorem pQ03_123 :
    Nodes.pack ((Q.drop 123).take 3) 11946 47 0 3 vQ03_126 = vQ03_123 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_123 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 123) 11946 47 0 3 0 = vQ03_123 :=
  Nodes.suffix (start := 123) (count := 3) next pQ03_123

private noncomputable def vQ03_119 : Nat :=
  fastBlock! Q 11946 47 0 3 119 4 vQ03_123

private theorem pQ03_119 :
    Nodes.pack ((Q.drop 119).take 4) 11946 47 0 3 vQ03_123 = vQ03_119 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_119 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 119) 11946 47 0 3 0 = vQ03_119 :=
  Nodes.suffix (start := 119) (count := 4) (qQ03_123 next) pQ03_119

private noncomputable def vQ03_115 : Nat :=
  fastBlock! Q 11946 47 0 3 115 4 vQ03_119

private theorem pQ03_115 :
    Nodes.pack ((Q.drop 115).take 4) 11946 47 0 3 vQ03_119 = vQ03_115 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_115 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 115) 11946 47 0 3 0 = vQ03_115 :=
  Nodes.suffix (start := 115) (count := 4) (qQ03_119 next) pQ03_115

private noncomputable def vQ03_111 : Nat :=
  fastBlock! Q 11946 47 0 3 111 4 vQ03_115

private theorem pQ03_111 :
    Nodes.pack ((Q.drop 111).take 4) 11946 47 0 3 vQ03_115 = vQ03_111 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_111 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 111) 11946 47 0 3 0 = vQ03_111 :=
  Nodes.suffix (start := 111) (count := 4) (qQ03_115 next) pQ03_111

private noncomputable def vQ03_107 : Nat :=
  fastBlock! Q 11946 47 0 3 107 4 vQ03_111

private theorem pQ03_107 :
    Nodes.pack ((Q.drop 107).take 4) 11946 47 0 3 vQ03_111 = vQ03_107 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_107 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 107) 11946 47 0 3 0 = vQ03_107 :=
  Nodes.suffix (start := 107) (count := 4) (qQ03_111 next) pQ03_107

private noncomputable def vQ03_103 : Nat :=
  fastBlock! Q 11946 47 0 3 103 4 vQ03_107

private theorem pQ03_103 :
    Nodes.pack ((Q.drop 103).take 4) 11946 47 0 3 vQ03_107 = vQ03_103 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_103 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 103) 11946 47 0 3 0 = vQ03_103 :=
  Nodes.suffix (start := 103) (count := 4) (qQ03_107 next) pQ03_103

private noncomputable def vQ03_99 : Nat :=
  fastBlock! Q 11946 47 0 3 99 4 vQ03_103

private theorem pQ03_99 :
    Nodes.pack ((Q.drop 99).take 4) 11946 47 0 3 vQ03_103 = vQ03_99 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_99 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 99) 11946 47 0 3 0 = vQ03_99 :=
  Nodes.suffix (start := 99) (count := 4) (qQ03_103 next) pQ03_99

private noncomputable def vQ03_95 : Nat :=
  fastBlock! Q 11946 47 0 3 95 4 vQ03_99

private theorem pQ03_95 :
    Nodes.pack ((Q.drop 95).take 4) 11946 47 0 3 vQ03_99 = vQ03_95 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_95 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 95) 11946 47 0 3 0 = vQ03_95 :=
  Nodes.suffix (start := 95) (count := 4) (qQ03_99 next) pQ03_95

private noncomputable def vQ03_91 : Nat :=
  fastBlock! Q 11946 47 0 3 91 4 vQ03_95

private theorem pQ03_91 :
    Nodes.pack ((Q.drop 91).take 4) 11946 47 0 3 vQ03_95 = vQ03_91 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_91 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 91) 11946 47 0 3 0 = vQ03_91 :=
  Nodes.suffix (start := 91) (count := 4) (qQ03_95 next) pQ03_91

private noncomputable def vQ03_87 : Nat :=
  fastBlock! Q 11946 47 0 3 87 4 vQ03_91

private theorem pQ03_87 :
    Nodes.pack ((Q.drop 87).take 4) 11946 47 0 3 vQ03_91 = vQ03_87 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_87 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 87) 11946 47 0 3 0 = vQ03_87 :=
  Nodes.suffix (start := 87) (count := 4) (qQ03_91 next) pQ03_87

private noncomputable def vQ03_83 : Nat :=
  fastBlock! Q 11946 47 0 3 83 4 vQ03_87

private theorem pQ03_83 :
    Nodes.pack ((Q.drop 83).take 4) 11946 47 0 3 vQ03_87 = vQ03_83 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_83 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 83) 11946 47 0 3 0 = vQ03_83 :=
  Nodes.suffix (start := 83) (count := 4) (qQ03_87 next) pQ03_83

private noncomputable def vQ03_79 : Nat :=
  fastBlock! Q 11946 47 0 3 79 4 vQ03_83

private theorem pQ03_79 :
    Nodes.pack ((Q.drop 79).take 4) 11946 47 0 3 vQ03_83 = vQ03_79 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_79 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 79) 11946 47 0 3 0 = vQ03_79 :=
  Nodes.suffix (start := 79) (count := 4) (qQ03_83 next) pQ03_79

private noncomputable def vQ03_75 : Nat :=
  fastBlock! Q 11946 47 0 3 75 4 vQ03_79

private theorem pQ03_75 :
    Nodes.pack ((Q.drop 75).take 4) 11946 47 0 3 vQ03_79 = vQ03_75 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_75 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 75) 11946 47 0 3 0 = vQ03_75 :=
  Nodes.suffix (start := 75) (count := 4) (qQ03_79 next) pQ03_75

private noncomputable def vQ03_71 : Nat :=
  fastBlock! Q 11946 47 0 3 71 4 vQ03_75

private theorem pQ03_71 :
    Nodes.pack ((Q.drop 71).take 4) 11946 47 0 3 vQ03_75 = vQ03_71 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_71 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 71) 11946 47 0 3 0 = vQ03_71 :=
  Nodes.suffix (start := 71) (count := 4) (qQ03_75 next) pQ03_71

private noncomputable def vQ03_67 : Nat :=
  fastBlock! Q 11946 47 0 3 67 4 vQ03_71

private theorem pQ03_67 :
    Nodes.pack ((Q.drop 67).take 4) 11946 47 0 3 vQ03_71 = vQ03_67 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

private theorem qQ03_67 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 67) 11946 47 0 3 0 = vQ03_67 :=
  Nodes.suffix (start := 67) (count := 4) (qQ03_71 next) pQ03_67

private theorem pQ03_63 :
    Nodes.pack ((Q.drop 63).take 4) 11946 47 0 3 vQ03_67 = vQ03_63 := by
  rw [← Nodes.fastPack_eq]
  decide +kernel

theorem linkQ03_63 (next : Nodes.pack (Q.drop 126) 11946 47 0 3 0 = vQ03_126) : Nodes.pack (Q.drop 63) 11946 47 0 3 0 = vQ03_63 :=
  Nodes.suffix (start := 63) (count := 4) (qQ03_67 next) pQ03_63

end Erdos699.Peaks.Eight.Ord0162.P188
