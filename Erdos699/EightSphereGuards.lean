module

public import Erdos699.EightSphereEnergy
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Linear inequalities in the reduced coordinates

A barrier can certify the nonnegativity of any original coordinate
or of one of the linear constraints. The checker compares coefficients
after scaling by a nonnegative integer. Missing claims give a zero barrier.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
set_option Elab.async false
set_option maxHeartbeats 1300000

abbrev Claim := ℕ × ℕ × Barrier

def guardRows (v : List Row) (l : List Layer) (c : List Row) :=
  v ++ c.map (compose (lastUnit l.length :: v))

def guardRow (v : List Row) (l : List Layer) (c : List Row) (a : Claim) : Row :=
  let (i,m,g) := a
  add (add (mul g.c (lastUnit l.length)) (linear l g.u))
    (mul (-(m:ℤ)) ((guardRows v l c).getD i []))

def guards (v : List Row) (l : List Layer) (c : List Row) (gs : List Claim) : Bool :=
  gs.all fun a => (guardRow v l c a).all (fun z => decide (z = 0))

def gates (gs : List Claim) (i : ℕ) : Barrier := (gs.getD i (0,0,⟨0,[]⟩)).2.2

private theorem all_zero (x : Row) {r : Row}
    (h : r.all (fun z => decide (z = 0)) = true) : dotZ x r = 0 := by
  induction r generalizing x with
  | nil => exact dotZ_empty _
  | cons a r ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases x with
    | nil => rfl
    | cons b x => rw [dotZ,h.1,zero_mul,zero_add,ih x h.2]

variable {x : List ℕ} {z : Row} {v c : List Row} {l : List Layer} {gs : List Claim}

private theorem row_pos (hz : z.length = l.length)
    (hx : v.map (dotZ (z++[1])) = x.map Int.ofNat) (hc : Holds x c) (i : ℕ) :
    0 ≤ dotZ (z++[1]) ((guardRows v l c).getD i []) := by
  by_cases hi : i < (guardRows v l c).length
  · rw [List.getD_eq_getElem _ _ hi]
    have hm : (guardRows v l c)[i] ∈ v ++ c.map (compose (lastUnit l.length :: v)) :=
      List.getElem_mem hi
    rw [List.mem_append] at hm
    rcases hm with h|h
    · have h' := List.mem_map_of_mem (f:=dotZ (z++[1])) h
      rw [hx,List.mem_map] at h'
      obtain ⟨k,_,he⟩ := h'
      exact le_trans (show (0:ℤ) ≤ Int.ofNat k by exact Int.natCast_nonneg k) he.le
    · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
      rw [← he,recovered_eval (lastUnit_eval hz) hx]
      exact hc r hr
  rw [List.getD_eq_default _ _ (by omega),dotZ_empty]

theorem guards_sound (hz : z.length = l.length)
    (hx : v.map (dotZ (z++[1])) = x.map Int.ofNat) (hc : Holds x c)
    (ho : guards v l c gs = true) (i : ℕ) :
    (gates gs i).holds l (z++[1]) := by
  unfold gates
  by_cases hi : i < gs.length
  · rw [List.getD_eq_getElem _ _ hi]
    have he := all_zero (z++[1]) (List.all_eq_true.mp ho _ (List.getElem_mem hi))
    generalize gs[i] = a at he ⊢
    obtain ⟨j,m,g⟩ := a
    change 0 ≤ g.c + dotZ (z++[1]) (linear l g.u)
    rw [guardRow,dotZ_add,dotZ_add,dotZ_mul,lastUnit_eval hz,dotZ_mul] at he
    have hm := mul_nonneg (show (0:ℤ) ≤ m by omega) (row_pos hz hx hc j)
    linarith only [hm,he]
  rw [List.getD_eq_default _ _ (by omega)]
  change 0 ≤ (0:ℤ) + dotZ (z++[1]) (linear l [])
  have hl : linear l [] = [] := by cases l <;> rfl
  rw [hl,dotZ_empty,zero_add]

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Sphere
