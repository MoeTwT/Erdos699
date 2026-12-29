module

public import Erdos699.EightSphereRecover
import all Erdos699.EightSphereRecover
import all Erdos699.EightGeoSignedCut
import Mathlib.Data.List.GetD

/-! # Recovery of coordinates after clearing a denominator of two

The rows of q give reduced coordinates on the affine subspace defined
by e. A final coordinate one absorbs the translation back to the original
space. Each recovered coordinate is checked modulo the equality rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 1400000

def scaled (n : ℕ) (e q v u : List Row) : Bool :=
  decide (v.length = n) &&
    (List.range n).all fun i =>
      (add (mul 2 (compose (q ++ [[1]]) (v.getD i [])))
        (add (Cut.sum e (u.getD i [])) (mul 2 (negUnit (i+1))))).all (fun z => decide (z = 0))

private theorem scaled_all_zero (x : List ℕ) {r : Row}
    (h : r.all (fun z => decide (z = 0)) = true) : dot x r = 0 := by
  induction r generalizing x with
  | nil => cases x <;> rfl
  | cons a r ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases x with
    | nil => rfl
    | cons b x => rw [dot,h.1,zero_mul,zero_add,ih x h.2]

theorem scaled_sound {x : List ℕ} {n : ℕ} {e q v u : List Row}
    (hx : x.length = n) (he : Zeros x e) (h : scaled n e q v u = true) :
    v.map (dotZ ((q.map (dot (1::x))) ++ [1])) = x.map Int.ofNat := by
  rw [scaled,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply List.ext_getElem
  · simp only [List.length_map,h.1,hx]
  intro i hi hi'
  rw [List.length_map] at hi hi'
  have hr := scaled_all_zero (1::x) (h.2 i (List.mem_range.mpr (hi.trans_eq h.1)))
  have hc : dot (1::x) [1] = 1 := by cases x <;> simp [dot]
  rw [dot_add,dot_add,dot_mul,dot_mul,compose_nat,Cut.dot_sum he,zero_add,
    List.map_append,List.map_cons,List.map_nil,hc,negUnit,dot,zero_mul,zero_add,
    negUnit_value,List.getD_eq_getElem v [] hi,List.getD_eq_getElem x 0 hi'] at hr
  rw [List.getElem_map,List.getElem_map]
  change _ = (x[i]:ℤ)
  omega

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
