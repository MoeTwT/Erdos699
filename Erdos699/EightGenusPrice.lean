module

public import Erdos699.EightGeoSignedCut
import all Erdos699.EightGeoSignedCut
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer prices for the genus and support constraints

For an entry of multiplicity x the genus cost is x(x−1), and the
support cost is one if x is positive. The linear term may have either
sign. A single integer division finds the minimum after both penalties.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
set_option Elab.async false
set_option maxHeartbeats 1700000

def energy (x : List ℕ) : ℕ := (x.map (fun m => m*(m-1))).sum
def support (x : List ℕ) : ℕ := (x.filter (fun m => decide (0 < m))).length
def vertex (g : ℕ) (a : ℤ) : ℤ := if 0 ≤ a then 0 else -(a / (2*(g:ℤ)))

def floorCost (g t : ℕ) (a : ℤ) : ℤ :=
  let m := vertex g a
  min 0 ((t:ℤ) + m*(a+(g:ℤ)*(m-1)))

def good (k g t G N : ℕ) (r : Row) : Bool :=
  if g = 0 then Cut.good k r else
  match r with
  | [] => true
  | a::as => decide (-(k:ℤ) < a - (g:ℤ)*G - (t:ℤ)*N + (as.map (floorCost g t)).sum)

private theorem vertex_min {g : ℕ} (hg : 0 < g) (a : ℤ) (x : ℕ) :
    vertex g a * (a+(g:ℤ)*(vertex g a-1)) ≤ a*x+(g:ℤ)*((x*(x-1):ℕ):ℤ) := by
  have he : ((x*(x-1):ℕ):ℤ) = (x:ℤ)*((x:ℤ)-1) := by
    cases x with
    | zero => rfl
    | succ x => rw [Nat.succ_sub_one,Nat.cast_mul,Nat.cast_succ]; ring
  rw [he]
  by_cases ha : 0 ≤ a
  · rw [vertex,ite_eq_left ha,zero_mul]
    rw [← he]
    exact add_nonneg (mul_nonneg ha (by omega)) (mul_nonneg (by omega) (by omega))
  rw [vertex,ite_eq_right ha]
  let m := -(a / (2*(g:ℤ)))
  have hpos : 0 < 2*(g:ℤ) := by omega
  have hl : 0 ≤ a+2*(g:ℤ)*m := by
    unfold m
    linarith [Int.ediv_mul_le a hpos.ne']
  have hh : a+2*(g:ℤ)*(m-1) ≤ 0 := by
    unfold m
    linarith [Int.lt_ediv_add_one_mul_self a hpos]
  change m*(a+(g:ℤ)*(m-1)) ≤ _
  rcases lt_trichotomy (x:ℤ) m with hx|hx|hx
  · have h : a+(g:ℤ)*((x:ℤ)+m-1) ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ m-1 by omega) (show 0 ≤ (g:ℤ) by omega)]
    linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) h]
  · rw [hx]; exact le_of_eq (by ring)
  · have h : 0 ≤ a+(g:ℤ)*((x:ℤ)+m-1) := by
      linarith [mul_le_mul_of_nonneg_left (show m+1 ≤ (x:ℤ) by omega) (show 0 ≤ (g:ℤ) by omega)]
    linarith [mul_nonneg (sub_nonneg.mpr hx.le) h]

theorem floor_le {g : ℕ} (hg : 0 < g) (t : ℕ) (a : ℤ) (x : ℕ) :
    floorCost g t a ≤ a*x + (g:ℤ)*((x*(x-1):ℕ):ℤ) + (if 0 < x then (t:ℤ) else 0) := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx,add_comm]
    exact (min_le_right _ _).trans (add_le_add_right (vertex_min hg a x) _)
  rw [show x = 0 by omega]
  simpa only [Nat.cast_zero,mul_zero,add_zero,lt_self_iff_false,↓reduceIte,
    Nat.zero_mul] using (show floorCost g t a ≤ 0 from min_le_left _ _)

theorem list_bound {g : ℕ} (hg : 0 < g) (t : ℕ) (x : List ℕ) (r : Row) :
    (r.map (floorCost g t)).sum ≤ dot x r + (g:ℤ)*energy x + (t:ℤ)*support x := by
  induction r generalizing x with
  | nil =>
    have hd : dot x [] = 0 := by cases x <;> rfl
    simp only [List.map_nil,List.sum_nil,hd,zero_add]
    exact add_nonneg (mul_nonneg (by omega) (by omega)) (mul_nonneg (by omega) (by omega))
  | cons a r ih =>
    have h : floorCost g t a ≤ 0 := min_le_left _ _
    cases x with
    | nil =>
      have hb := ih []
      simp only [List.map_cons,List.sum_cons,energy,support,List.map_nil,List.sum_nil,
        List.filter_nil,List.length_nil,Nat.cast_zero,mul_zero,dot] at hb ⊢
      omega
    | cons b x =>
      have hb := ih x
      have ha := floor_le hg t a b
      by_cases hu : 0 < b
      · simp only [energy,support,List.map_cons,List.sum_cons,List.filter_cons,hu,
          decide_true,↓reduceIte,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,dot] at hb ha ⊢
        omega
      · simp only [energy,support,List.map_cons,List.sum_cons,List.filter_cons,hu,
          decide_false,Bool.false_eq_true,↓reduceIte,Nat.cast_add,mul_add,dot] at hb ha ⊢
        omega

theorem good_sound {x : List ℕ} {k g t G N : ℕ} {r : Row} (hk : 0 < k)
    (hG : energy x ≤ G) (hN : support x ≤ N) (h : good k g t G N r = true) :
    -(k:ℤ) < dot (1::x) r := by
  by_cases hg : g = 0
  · rw [good.eq_def,ite_eq_left hg] at h
    exact Cut.good_ok hk _ h
  cases r with
  | nil => simp [dot,hk]
  | cons a r =>
    rw [good,ite_eq_right hg,decide_eq_true_eq] at h
    have hl := list_bound (show 0 < g by omega) t x r
    have h₁ := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hG) (show 0 ≤ (g:ℤ) by omega)
    have h₂ := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hN) (show 0 ≤ (t:ℤ) by omega)
    rw [dot,Nat.cast_one,mul_one]
    omega

end Erdos699.Peaks.Eight.Quint.Geo.Cut.Price
