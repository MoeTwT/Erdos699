module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Integer cuts for bounded arrays of nonnegative orders

A row lists the constant followed by the coefficients. An equality row
evaluates to zero and an inequality row evaluates to a nonnegative integer.
For each deduction, subtract a signed combination of equalities and a
nonnegative combination of inequalities from a positive multiple of the
new row. Nonnegative variable coefficients and a constant strictly greater
than the negative multiplier suffice to justify rounding up.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.Cut
set_option Elab.async false
set_option maxHeartbeats 1300000

abbrev Row := List ℤ

def dot : List ℕ → Row → ℤ
  | x::xs, a::as => a*x + dot xs as
  | _, _ => 0

def add : Row → Row → Row
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: add as bs

def mul (k : ℤ) (r : Row) : Row := r.map (k*·)

def sum : List Row → List ℤ → Row
  | r::rs, k::ks => add (mul k r) (sum rs ks)
  | _, _ => []

def sub (c : List Row) : List (ℕ × ℕ) → Row
  | [] => []
  | (i,k)::ws => add (mul (-(k:ℤ)) (c.getD i [])) (sub c ws)

def good (k : ℕ) : Row → Bool
  | [] => true
  | a::as => decide (-(k:ℤ) < a) && as.all (fun z => decide (0 ≤ z))

structure Witness where
  den : ℕ
  eqs : List ℤ
  cuts : List (ℕ × ℕ)

def proves (e c : List Row) (w : Witness) (r : Row) :=
  decide (0 < w.den) &&
    good w.den (add (mul w.den r) (add (sum e w.eqs) (sub c w.cuts)))

inductive Proof where
  | done (w : Witness)
  | cut (r : Row) (w : Witness) (next : Proof)
  | split (r : Row) (yes no : Proof)

def check (e c : List Row) : Proof → Bool
  | .done w => proves e c w [-1]
  | .cut r w p => proves e c w r && check e (r::c) p
  | .split r p q => check e (r::c) p && check e (add [-1] (mul (-1) r)::c) q

def Zeros (x : List ℕ) (e : List Row) := ∀ r ∈ e, dot (1::x) r = 0
def Holds (x : List ℕ) (c : List Row) := ∀ r ∈ c, 0 ≤ dot (1::x) r

variable {x : List ℕ} {e c : List Row}

theorem dot_add (x : List ℕ) (r s : Row) :
    dot x (add r s) = dot x r + dot x s := by
  induction r generalizing s x with
  | nil => cases x <;> simp [add,dot]
  | cons a r ih =>
    cases s with
    | nil => cases x <;> simp [add,dot]
    | cons b s =>
      cases x with
      | nil => simp [dot]
      | cons x xs => simp only [dot,add,ih]; ring

theorem dot_mul (x : List ℕ) (r : Row) (k : ℤ) :
    dot x (mul k r) = k * dot x r := by
  induction r generalizing x with
  | nil => cases x <;> simp [dot,mul]
  | cons a r ih =>
    cases x with
    | nil => simp [dot]
    | cons x xs => simp only [dot,mul,List.map_cons] at *; rw [ih]; ring

private theorem dot_sum (he : Zeros x e) (ks : List ℤ) :
    dot (1::x) (sum e ks) = 0 := by
  induction e generalizing ks with
  | nil => cases ks <;> rfl
  | cons a e ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      rw [sum,dot_add,dot_mul,he a (by simp),ih (fun r hr => he _ (List.mem_cons_of_mem _ hr))]
      simp

private theorem dot_sub (hc : Holds x c) (ws : List (ℕ × ℕ)) :
    dot (1::x) (sub c ws) ≤ 0 := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
    rcases w with ⟨i,k⟩
    have ha : 0 ≤ dot (1::x) (c.getD i []) := by
      by_cases h : i < c.length
      · rw [List.getD_eq_getElem _ _ h]
        exact hc _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (by omega)]
        exact le_rfl
    rw [sub,dot_add,dot_mul]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega) ha) ih

private theorem pos {r : Row} (h : r.all (fun z => decide (0 ≤ z)) = true) : 0 ≤ dot x r := by
  induction r generalizing x with
  | nil => cases x <;> exact le_rfl
  | cons a r ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    cases x with
    | nil => exact le_rfl
    | cons x xs => exact add_nonneg (mul_nonneg h.1 (by omega)) (ih h.2)

private theorem good_ok {k : ℕ} (hk : 0 < k) (r : Row) (h : good k r = true) :
    -(k:ℤ) < dot (1::x) r := by
  cases r with
  | nil => simp [dot,hk]
  | cons a r =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
    have hp := pos (x:=x) h.2
    simp only [dot,Nat.cast_one,mul_one]
    omega

theorem proves_ok (he : Zeros x e) (hc : Holds x c) {w : Witness} {r : Row}
    (hp : proves e c w r = true) : 0 ≤ dot (1::x) r := by
  simp only [proves,Bool.and_eq_true,decide_eq_true_eq] at hp
  have h := good_ok (x:=x) hp.1 _ hp.2
  rw [dot_add,dot_add,dot_mul,dot_sum he] at h
  have hh := dot_sub hc w.cuts
  by_contra hn
  have ht := mul_le_mul_of_nonneg_left (show dot (1::x) r ≤ -1 by omega)
    (show 0 ≤ (w.den:ℤ) by omega)
  rw [mul_neg_one] at ht
  omega

private theorem extend (hc : Holds x c) {r : Row} (hr : 0 ≤ dot (1::x) r) :
    Holds x (r::c) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | ha
  · exact hr
  · exact hc _ ha

theorem reject (he : Zeros x e) (hc : Holds x c) {p : Proof} (h : check e c p = true) : False := by
  induction p generalizing c with
  | done w =>
    have hg := proves_ok he hc (w:=w) (r:=[-1]) h
    cases x <;> simp [dot] at hg
  | cut r w p ih =>
    rw [check,Bool.and_eq_true] at h
    exact ih (extend hc (proves_ok he hc h.1)) h.2
  | split r p q ih jq =>
    rw [check,Bool.and_eq_true] at h
    by_cases hr : 0 ≤ dot (1::x) r
    · exact ih (extend hc hr) h.1
    · apply jq (extend hc (r:=add [-1] (mul (-1) r)) ?_) h.2
      rw [dot_add,dot_mul]
      have hz : dot (1::x) [-1] = -1 := by cases x <;> simp [dot]
      rw [hz]
      omega

end Erdos699.Peaks.Eight.Quint.Geo.Cut
