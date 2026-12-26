module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.List.Basic

/-!
# Linear elimination for the three peak levels in column seven

A joint Padé upper bound on the sum of three truncated linear terms is
expanded into a disjunction of ordinary linear bounds. A branch closes
when a nonnegative integer combination of available inequalities has
nonnegative left coefficients and negative right side. The certificate
uses a preorder traversal. All children of a split must be discharged.
-/

@[expose] public section
namespace Erdos699.Seven.Forest

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  r : ℤ

def Row.holds (p : Row) (x y z : ℕ) : Prop :=
  p.a * (x:ℤ) + p.b * (y:ℤ) + p.c * (z:ℤ) ≤ p.r

structure Source where
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  k : ℕ

def Source.holds (s : Source) (x y z : ℕ) : Prop :=
  min (s.a*x) s.u + min (s.b*y) s.v + min (s.c*z) s.w < s.k

def choices (a u : ℕ) : List (ℕ × ℕ) :=
  if a = 0 then [(0, 0)] else [(a, 0), (0, u)]

def Source.edges (s : Source) : List Row :=
  if s.k = s.u + s.v + s.w then
    [⟨s.a,0,0,(s.u:ℤ)-1⟩, ⟨0,s.b,0,(s.v:ℤ)-1⟩, ⟨0,0,s.c,(s.w:ℤ)-1⟩]
  else
    (choices s.a s.u).flatMap fun p =>
      (choices s.b s.v).flatMap fun q =>
        (choices s.c s.w).map fun t =>
          ⟨p.1, q.1, t.1, (s.k:ℤ)-1-p.2-q.2-t.2⟩

private theorem choose_one (a u x : ℕ) :
    ∃ p ∈ choices a u, p.1*x + p.2 = min (a*x) u := by
  by_cases h : a = 0
  · exact ⟨(0,0), by simp [choices,h], by simp [h]⟩
  by_cases e : a*x ≤ u
  · exact ⟨(a,0), by simp [choices,h], by simp [min_eq_left e]⟩
  exact ⟨(0,u), by simp [choices,h], by simp [min_eq_right (le_of_not_ge e)]⟩

theorem Source.exists_row {s : Source} {x y z : ℕ} (h : s.holds x y z) :
    ∃ p ∈ s.edges, p.holds x y z := by
  unfold holds at h
  unfold edges
  split
  · rename_i hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left,
      Row.holds,zero_mul,zero_add,add_zero,← Int.natCast_mul]
    omega
  obtain ⟨p,hp,ep⟩ := choose_one s.a s.u x
  obtain ⟨q,hq,eq⟩ := choose_one s.b s.v y
  obtain ⟨t,ht,et⟩ := choose_one s.c s.w z
  refine ⟨_, List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,
    List.mem_map.mpr ⟨t,ht,rfl⟩⟩⟩, ?_⟩
  simp only [Row.holds, ← Int.natCast_mul]
  omega

def Row.nil : Row := ⟨0,0,0,0⟩

def Row.addMul (v p : Row) (m : ℕ) : Row :=
  ⟨v.a + m*p.a, v.b + m*p.b, v.c + m*p.c, v.r + m*p.r⟩

private theorem Row.preserve {v p : Row} {x y z : ℕ}
    (hv : v.holds x y z) (hp : p.holds x y z) (m : ℕ) : (v.addMul p m).holds x y z := by
  unfold holds addMul at *
  have t := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg m)
  simp only [mul_add] at t
  simp only [add_mul, mul_assoc]
  omega

def aggregate (C : List Row) : List (ℕ × ℕ) → Row
  | [] => .nil
  | (i,w)::L => (aggregate C L).addMul (C[i]?.getD .nil) w

def rejects (r : Row) : Bool := decide (0 ≤ r.a ∧ 0 ≤ r.b ∧ 0 ≤ r.c ∧ r.r < 0)

private theorem get_default {α : Type} {L : List α} {P : α → Prop} {d : α}
    (hd : P d) (h : ∀ p ∈ L, P p) (i : ℕ) : P (L[i]?.getD d) := by
  by_cases hi : i < L.length
  · rw [List.getElem?_eq_getElem hi]
    exact h L[i] (List.getElem_mem hi)
  rw [List.getElem?_eq_none (by omega)]
  exact hd

def fits (x y z : ℕ) (C : List Row) : Prop := ∀ p ∈ C, p.holds x y z

theorem aggregate_sound {x y z : ℕ} {C : List Row} (h : fits x y z C)
    (L : List (ℕ × ℕ)) : (aggregate C L).holds x y z := by
  have hn : Row.nil.holds x y z := by simp [Row.nil,Row.holds]
  induction L with
  | nil => exact hn
  | cons p L ih =>
    exact Row.preserve ih (get_default (L := C) (P := fun r : Row => r.holds x y z) hn h p.1) p.2

private theorem reject_sound {x y z : ℕ} {p : Row}
    (hr : rejects p = true) (h : p.holds x y z) : False := by
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true hr
  unfold Row.holds at h
  have h0 := mul_nonneg ha (Int.natCast_nonneg x)
  have h1 := mul_nonneg hb (Int.natCast_nonneg y)
  have h2 := mul_nonneg hc (Int.natCast_nonneg z)
  omega

inductive Step where
  | split (i : ℕ)
  | leaf (ws : List (ℕ × ℕ))

def children (S : List Source) (C : List Row) (i : ℕ) : List (List Row) :=
  ((S[i]?.getD ⟨0,0,0,0,0,0,1⟩).edges.map fun r => r::C)

def check (S : List Source) : List (List Row) → List Step → Bool
  | stack, [] => stack.isEmpty
  | [], _::_ => false
  | C::stack, .split i::steps => check S (children S C i ++ stack) steps
  | C::stack, .leaf ws::steps => rejects (aggregate C ws) && check S stack steps

def satisfies (x y z : ℕ) (S : List Source) := ∀ s ∈ S, s.holds x y z

theorem sound {S : List Source} {x y z : ℕ} (hs : satisfies x y z S)
    {stack : List (List Row)} {steps : List Step} (hc : check S stack steps = true) :
    ∀ C ∈ stack, ¬ fits x y z C := by
  induction steps generalizing stack with
  | nil =>
    have hs0 : stack = [] := by simpa [check] using hc
    simp [hs0]
  | cons s steps ih =>
    cases stack with
    | nil => simp
    | cons C stack =>
      cases s with
      | split i =>
        rw [check] at hc
        intro Z hz hv
        rcases List.mem_cons.mp hz with rfl | hz
        · have h := get_default (L := S) (d := (⟨0,0,0,0,0,0,1⟩ : Source))
            (P := fun s : Source => s.holds x y z) (by simp [Source.holds]) hs i
          obtain ⟨p,hp,hv'⟩ := Source.exists_row h
          apply ih hc (p::Z) (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hv'
          exact hv q hq
        exact ih hc Z (List.mem_append_right _ hz) hv
      | leaf ws =>
        rw [check,Bool.and_eq_true] at hc
        intro Z hz hv
        rcases List.mem_cons.mp hz with rfl | hz
        · exact reject_sound hc.1 (aggregate_sound hv ws)
        exact ih hc.2 Z hz hv

end Erdos699.Seven.Forest
