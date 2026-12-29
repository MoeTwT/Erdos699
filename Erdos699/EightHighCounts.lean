module

public import Erdos699.EightHighConfig

/-! # A short list of support sizes on the four free rows

For a row of mass m on k points, the excess above the threshold is bounded
below both by m−qk and by 2m−(2q+1)k. The short occupied rows have at most
two and three points respectively.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Finset Nine Wide
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

def base (q m n : ℕ) := max (m - q*n) (2*m-(2*q+1)*n)

theorem base_le (r : Row) (q : ℕ) : base q r.total r.count ≤ load q r := by
  have h (m) :
      m ≤ extra q m + q*(if m = 0 then 0 else 1) ∧
      2*m ≤ extra q m + (2*q+1)*(if m = 0 then 0 else 1) := by
    unfold extra
    split <;> simp only [mul_zero,mul_one] <;> omega
  have a := h r.a
  have b := h r.b
  have c := h r.c
  have d := h r.d
  have e := h r.e
  have f := h r.f
  have g := h r.g
  have j := h r.h
  simp only [base,Row.count,Row.total,load,foldRow,Nat.mul_add,max_le_iff]
  omega

def overflow (q m : ℕ) (r : Row) := load q r - base q m r.count

def occCost (q : ℕ) (v : Quad) (t i j : ℕ) :=
  if i+j+2 ≤ t then base q v.c 1 + base q v.b i + base q v.d j + base q v.a (t-1-i-j)
  else 1000

def occupiedMin (q : ℕ) (v : Quad) (t : ℕ) :=
  let u := occCost q v t
  min (min (u 1 1) (u 1 2))
    (min (min (u 1 3) (u 2 1)) (min (u 2 2) (u 2 3)))

theorem min_occ {i j : ℕ} (q : ℕ) (v : Quad) (t : ℕ)
    (hi : 1 ≤ i ∧ i ≤ 2) (hj : 1 ≤ j ∧ j ≤ 3) :
    occupiedMin q v t ≤ occCost q v t i j := by
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;>
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl <;>
    simp only [occupiedMin,min_le_iff,le_refl,true_or,or_true]

structure Shape where
  b : ℕ
  c : ℕ
  e : ℕ
  slack : ℕ
  deriving DecidableEq

def code (v : Quad) := 1000*v.a+100*v.b+10*v.c+v.d

def shapes (d : ℕ) (v : Quad) : List Shape :=
  match d, code v with
  | 14, 3445 => [⟨4,5,5,1⟩, ⟨4,5,6,0⟩, ⟨4,6,5,0⟩, ⟨5,4,5,1⟩, ⟨5,4,6,0⟩, ⟨5,5,4,1⟩, ⟨5,5,5,2⟩, ⟨5,6,4,0⟩]
  | 14, 4444 => [⟨4,5,5,0⟩, ⟨5,4,5,0⟩, ⟨5,5,4,0⟩, ⟨5,5,5,1⟩, ⟨5,5,6,0⟩, ⟨5,6,5,0⟩]
  | 15, 3545 => [⟨4,5,5,2⟩, ⟨5,4,5,2⟩, ⟨5,5,4,2⟩, ⟨5,5,5,2⟩]
  | 15, 4544 => [⟨4,5,5,1⟩, ⟨4,5,6,0⟩, ⟨4,6,5,0⟩, ⟨5,4,5,1⟩, ⟨5,4,6,0⟩, ⟨5,5,4,1⟩, ⟨5,5,5,3⟩, ⟨5,5,6,0⟩, ⟨5,6,4,0⟩, ⟨5,6,5,0⟩]
  | 15, 5363 => [⟨5,5,5,1⟩]
  | 16, 4545 => [⟨4,5,5,1⟩, ⟨5,4,5,1⟩, ⟨5,5,4,1⟩, ⟨5,5,5,1⟩]
  | 16, 4554 => [⟨5,5,5,1⟩]
  | 16, 5454 => [⟨5,5,5,1⟩]
  | 17, 3556 => [⟨5,5,5,0⟩]
  | 17, 4546 => [⟨4,5,5,0⟩, ⟨5,4,5,0⟩, ⟨5,5,4,0⟩, ⟨5,5,5,1⟩]
  | 18, 4556 => [⟨5,5,5,0⟩]
  | 19, 5655 => [⟨5,5,5,0⟩]
  | 20, 5656 => [⟨5,5,5,0⟩]
  | 20, 5665 => [⟨5,5,5,0⟩]
  | 20, 5746 => [⟨4,5,5,0⟩, ⟨5,4,5,0⟩, ⟨5,5,4,0⟩, ⟨5,5,5,1⟩]
  | 20, 6565 => [⟨5,5,5,0⟩]
  | _, _ => []

def required (d : ℕ) (v : Quad) (a b c e : ℕ) :=
  let q := threshold d
  base q d a + base q d b + base q d c + base q d e +
    occupiedMin q v (24-(a+b+c+e))

def testCounts (d : ℕ) (v : Quad) (a b c e : ℕ) :=
  let m := required d v a b c e
  decide (small d v < m) ||
    (decide (a = 4) && (shapes d v).contains ⟨b,c,e,small d v-m⟩)

def tested (d : ℕ) (v : Quad) :=
  (List.range 4).all fun a => (List.range 5).all fun b =>
    (List.range 7).all fun c => (List.range 8).all fun e =>
      testCounts d v (a+1) (b+1) (c+1) (e+1)

def upperDegrees : List ℕ := [14,15,16,17,18,19,20]

theorem all_counts :
    upperDegrees.all (fun d => (targets d).all (tested d)) = true := by decide +kernel

theorem choose_shape {d a b c e : ℕ} {v : Quad}
    (hd : d ∈ upperDegrees) (hv : v ∈ targets d)
    (ha : 1 ≤ a ∧ a ≤ 4) (hb : 1 ≤ b ∧ b ≤ 5)
    (hc : 1 ≤ c ∧ c ≤ 7) (he : 1 ≤ e ∧ e ≤ 8)
    (hm : required d v a b c e ≤ small d v) :
    a = 4 ∧ (⟨b,c,e,small d v-required d v a b c e⟩ : Shape) ∈ shapes d v := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_counts d hd) v hv
  simp only [tested,List.all_eq_true,List.mem_range] at h
  specialize h a (by omega) b (by omega) c (by omega) e (by omega)
  simpa only [testCounts,decide_eq_false (not_lt.mpr hm),Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] using h

end Erdos699.Peaks.Eight.Quint.Geo.High
