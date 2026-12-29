module

public import Erdos699.EightTwinBase
public import Erdos699.EightClippedPrice
public import Erdos699.EightClippedPack
import all Mathlib.Data.List.Sort

/-!
# The two reflected central configurations

Each disjunct of the peak certificate has its own interpolation
plan. The first adds eleven order vectors and the second adds two.
Each vector costs at most 460 conditions.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
open Finset Slots Nine Solo ShortSpan TwentyThree Geo
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) (hc : strongCount n j ≤ 25)

def template (flip : Bool) : Mask
  | 2 => {0,2}
  | 5 => if flip then {4} else {1}
  | 6 => {1,2,3,4,5}
  | 7 => if flip then {1,2,3,4,5} else {2,3,4,5,6}
  | t => range (t+1)

private theorem sorted_eq {U V : Mask} (w : Plan) (h : ∀ t < 8, U t = V t) :
    w.sorted U = w.sorted V := by
  have he : (CutGrid.pts.filter fun p => decide (p.2 ∈ U p.1)) =
      (CutGrid.pts.filter fun p => decide (p.2 ∈ V p.1)) := by
    apply List.filter_congr
    intro p hp
    have ht := (by decide +kernel : ∀ q ∈ CutGrid.pts, q.1 < 8) p hp
    rw [h _ ht]
  unfold Plan.sorted Plan.positions
  rw [he]

private theorem fee_eq {U V : Mask} (w : Plan) (h : ∀ t < 8, U t = V t) :
    w.fee U = w.fee V := by
  unfold Plan.fee
  refine sum_congr rfl fun t ht => ?_
  rw [h _ (mem_range.mp ht)]

private def pair0 (flip : Bool) : Plan :=
  if flip then ⟨[136,109,92,114,88,113,77,66],[33,22,11,0],[37,33,15,0]⟩ else ⟨[136,109,92,114,88,113,77,66],[37,33,15,0],[33,22,11,0]⟩

private def orders0 : List (List ℕ) :=
  [[4,4,4,4,4,5,4,5,5,5,5,5,6,5,6,6,6,6,6,6,7,7,7,8,7],
   [4,4,4,4,4,4,5,5,5,5,5,5,6,5,6,6,6,6,6,6,7,7,7,7,8],
   [4,4,4,4,4,5,5,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,8],
   [4,4,4,4,4,5,5,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,8],
   [4,4,4,4,4,5,5,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,8],
   [4,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,7,7],
   [4,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,7,7],
   [4,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,7,7],
   [3,4,4,4,4,5,5,5,5,5,5,5,6,5,6,6,6,6,6,7,7,7,7,7,7],
   [4,4,4,4,4,5,5,4,5,5,5,5,6,5,6,6,6,6,6,6,7,7,7,8,7],
   [4,4,4,4,4,4,5,5,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,8,7]]

private theorem checked0 (flip : Bool) :
    Packed ((pair0 flip).sorted (template flip)) orders0 = true ∧
    (pair0 flip).fee (template flip) ≤ 663 := by
  unfold Plan.sorted Plan.positions
  rw [List.map_mergeSort (s:=fun x y : ℕ => decide (x ≤ y)) (fun _ _ _ _ => rfl),
    List.mergeSort_eq_insertionSort (· ≤ ·)]
  cases flip <;> decide +kernel

include hij hj hbad hr hc in
private theorem gain0 (flip : Bool) (hm : ∀ t < 8, strongMarks n j t = template flip t) :
    323664252 ≤ Quad.dot ⟨113,109,136,92⟩ (levels n) := by
  obtain ⟨hp,hf⟩ := checked0 flip
  have hb := packed29 hij hj hbad hr hc (pair0 flip) orders0
    (by rw [sorted_eq _ hm]; exact hp) (L:=663) (by rw [fee_eq _ hm]; exact hf)
  cases flip <;> exact hb

private def pair1 (flip : Bool) : Plan :=
  if flip then ⟨[32,22,21,22,18,18,14,12],[8,4,2,0],[10,6,4,0]⟩ else ⟨[32,22,21,22,18,18,14,12],[10,6,4,0],[8,4,2,0]⟩

private def orders1 : List (List ℕ) :=
  [[4,4,4,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,7,7],
   [4,4,4,4,4,4,5,4,5,5,5,5,6,6,6,6,6,6,6,7,7,7,7,7,7]]

private theorem checked1 (flip : Bool) :
    Packed ((pair1 flip).sorted (template flip)) orders1 = true ∧
    (pair1 flip).fee (template flip) ≤ 95 := by
  unfold Plan.sorted Plan.positions
  rw [List.map_mergeSort (s:=fun x y : ℕ => decide (x ≤ y)) (fun _ _ _ _ => rfl),
    List.mergeSort_eq_insertionSort (· ≤ ·)]
  cases flip <;> decide +kernel

include hij hj hbad hr hc in
private theorem gain1 (flip : Bool) (hm : ∀ t < 8, strongMarks n j t = template flip t) :
    66808070 ≤ Quad.dot ⟨18,22,32,21⟩ (levels n) := by
  obtain ⟨hp,hf⟩ := checked1 flip
  have hb := packed29 hij hj hbad hr hc (pair1 flip) orders1
    (by rw [sorted_eq _ hm]; exact hp) (L:=95) (by rw [fee_eq _ hm]; exact hf)
  cases flip <;> exact hb

include hij hj hbad hr hc in
theorem deny (flip : Bool) (hm : ∀ t < 8, strongMarks n j t = template flip t) : False := by
  rcases price0 hij hj hbad hr with h|h
  · exact (Nat.not_le_of_lt h) (gain0 hij hj hbad hr hc flip hm)
  · exact (Nat.not_le_of_lt h) (gain1 hij hj hbad hr hc flip hm)

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected.Twin
