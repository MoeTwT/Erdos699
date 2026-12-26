module

public import Erdos699.EightEarlySixFive
public import Erdos699.EightEarlySixTwo
public import Erdos699.EightEarlyWeighted

/-!
# Control of the levels at 3 and 7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Grid.LastSix
open Slots Nine Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

def extraH : List Cut := [
  ⟨0,878021,971623,1849644⟩,
  ⟨0,898576,904727,1803303⟩,
  ⟨0,883714,919589,1803303⟩,
  ⟨0,880659,951852,1832511⟩,
  ⟨0,886000,906061,1792061⟩,
  ⟨0,913402,902741,1816143⟩,
  ⟨0,887366,971622,1849642⟩,
  ⟨0,1000000,711571,1683970⟩,
  ⟨0,898575,919588,1803301⟩,
  ⟨0,885999,906719,1792059⟩,
  ⟨0,913401,905999,1816141⟩,
  ⟨0,971401,899999,1831955⟩,
  ⟨0,951999,882024,1815339⟩,
  ⟨0,939021,869999,1804224⟩]

theorem validExtraH {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Valid extraH 0 (levels n).b (levels n).d := by
  unfold Valid extraH
  refine List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    List.forall_mem_cons.mpr ⟨?_,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have h : low 9 1000000 n 3 ≤ 878020 ∨ low 9 1000000 n 7 ≤ 971622 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 898575 ∨ low 9 1000000 n 7 ≤ 904726 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 883713 ∨ low 9 1000000 n 7 ≤ 919588 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 880658 ∨ low 9 1000000 n 7 ≤ 951851 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 885999 ∨ low 9 1000000 n 7 ≤ 906060 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h : low 9 1000000 n 3 ≤ 913401 ∨ low 9 1000000 n 7 ≤ 902740 :=
      edge hn hn14 (by decide) (by decide) (by decide +kernel)
    clear hn
    simp only [Cut.holds, levels, Quad.pack]
    omega
  · have h := Pair37.cut1_holds hn hn14
    simpa only [Pair37.cut1, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut3_holds hn hn14
    simpa only [Pair37.cut3, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut4_holds hn hn14
    simpa only [Pair37.cut4, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut6_holds hn hn14
    simpa only [Pair37.cut6, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut8_holds hn hn14
    simpa only [Pair37.cut8, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut9_holds hn hn14
    simpa only [Pair37.cut9, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut10_holds hn hn14
    simpa only [Pair37.cut10, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h
  · have h := Pair37.cut11_holds hn hn14
    simpa only [Pair37.cut11, Pair37.cut, Combine.Row.holds, Combine.Row.value,
      Cut.holds, one_mul, zero_mul, min_self, Nat.add_zero, Nat.zero_add] using h

end Erdos699.Peaks.Eight.Grid.LastSix
