module

public import Erdos699.EightSphereQuadratic
import all Erdos699.EightGeoSignedCut
import Mathlib.Data.List.GetD

/-! # Recovery of all coordinates from a shorter integer vector

The rows of q give reduced coordinates on the affine subspace defined
by e. A final coordinate one absorbs the translation back to the original
space. Each recovered coordinate is checked modulo the equality rows.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 1400000

def compose (v : List Row) (r : Row) : Row := Cut.sum v r

theorem compose_sound (x : List ℤ) (v : List Row) (r : Row) :
    dotZ x (compose v r) = dotZ (v.map (dotZ x)) r := by
  unfold compose
  induction v generalizing r with
  | nil => cases x <;> cases r <;> rfl
  | cons a v ih =>
    cases r with
    | nil => cases x <;> rfl
    | cons k r =>
      rw [Cut.sum,dotZ_add,dotZ_mul,ih,List.map_cons,dotZ]

theorem compose_nat (x : List ℕ) (v : List Row) (r : Row) :
    dot x (compose v r) = dotZ (v.map (dot x)) r := by
  rw [← dotZ_nat,compose_sound,show dotZ (x.map Int.ofNat) = dot x by
    exact funext (dotZ_nat x)]

def negUnit : ℕ → Row
  | 0 => [-1]
  | i+1 => 0 :: negUnit i

private theorem negUnit_value (x : List ℕ) (i : ℕ) :
    dot x (negUnit i) = -(x.getD i 0 : ℤ) := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp [dot]
    | cons a x =>
      have h : dot x [] = 0 := by cases x <;> rfl
      simp [negUnit,dot,h]
  | succ i ih =>
    cases x with
    | nil => simp [dot]
    | cons a x =>
      rw [negUnit,dot,zero_mul,zero_add,ih]
      rfl

def recover (n : ℕ) (e q v u : List Row) : Bool :=
  decide (v.length = n) &&
    (List.range n).all fun i =>
      (add (compose (q ++ [[1]]) (v.getD i []))
        (add (Cut.sum e (u.getD i [])) (negUnit (i+1)))).all (fun z => decide (z = 0))

private theorem all_zero (x : List ℕ) {r : Row}
    (h : r.all (fun z => decide (z = 0)) = true) : dot x r = 0 := by
  induction r generalizing x with
  | nil => cases x <;> rfl
  | cons a r ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases x with
    | nil => rfl
    | cons b x => rw [dot,h.1,zero_mul,zero_add,ih x h.2]

theorem recover_sound {x : List ℕ} {n : ℕ} {e q v u : List Row}
    (hx : x.length = n) (he : Zeros x e) (h : recover n e q v u = true) :
    v.map (dotZ ((q.map (dot (1::x))) ++ [1])) = x.map Int.ofNat := by
  rw [recover,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply List.ext_getElem
  · simp only [List.length_map,h.1,hx]
  intro i hi hi'
  rw [List.length_map] at hi hi'
  have hr := all_zero (1::x) (h.2 i (List.mem_range.mpr (hi.trans_eq h.1)))
  have hc : dot (1::x) [1] = 1 := by cases x <;> simp [dot]
  rw [dot_add,dot_add,compose_nat,Cut.dot_sum he,zero_add,
    List.map_append,List.map_cons,List.map_nil,hc,negUnit,dot,zero_mul,zero_add,
    negUnit_value,List.getD_eq_getElem v [] hi,List.getD_eq_getElem x 0 hi'] at hr
  rw [List.getElem_map,List.getElem_map]
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
