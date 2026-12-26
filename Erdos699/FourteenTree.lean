module

public import Erdos699.FourteenBox

/-!
# Decision trees for the six weighted peaks

An edge (p,q,u,v) asserts that the level at p is at most u or the
level at q is at most v. A split uses a zero-based index into the edge
list. Both branches must succeed. A leaf recomputes the weighted bound
from the six caps accumulated along its path.
-/

@[expose] public section
namespace Erdos699.Peaks.Fourteen
open Slots

set_option exponentiation.threshold 1000000

abbrev Edge := ℕ × ℕ × ℕ × ℕ

def holds (n : ℕ) (e : Edge) : Prop :=
  Nat.clog n ((top n 14 e.1)^1000000) ≤ e.2.2.1 ∨
  Nat.clog n ((top n 14 e.2.1)^1000000) ≤ e.2.2.2

def Holds (n : ℕ) (E : List Edge) : Prop := ∀ e ∈ E, holds n e

inductive Tree where
  | leaf
  | split (i : ℕ) (left right : Tree)

def tighten (U : ℕ → ℕ) (p u q : ℕ) : ℕ := if q = p then min (U q) u else U q

def walk (m : ℕ → ℕ) (Z : ℕ) (E : List Edge) : (ℕ → ℕ) → Tree → Bool
  | U, .leaf => decide (box m [U 2,U 3,U 5,U 7,U 11,U 13] ≤ Z)
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => walk m Z E (tighten U p u) l && walk m Z E (tighten U q v) r

def check (m : ℕ → ℕ) (Z : ℕ) (E : List Edge) (c : Tree) : Bool :=
  walk m Z E (fun _ => 1000000) c

theorem walk_sound {n Z : ℕ} {pos m U : ℕ → ℕ} {E : List Edge} {c : Tree}
    (hn : 14 ≤ n) (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hm : ∀ s < 13, m (s+1) ≤ m s) (hE : Holds n E)
    (hU : ∀ p ∈ indices 14, Nat.clog n ((top n 14 p)^1000000) ≤ U p)
    (h : walk m Z E U c = true) :
    (∑ p ∈ indices 14, m (pos p) * Nat.clog n ((top n 14 p)^1000000)) ≤ Z := by
  induction c generalizing U with
  | leaf =>
    simp only [walk, decide_eq_true_eq] at h
    exact (box_sound hn ht hd hm hU).trans h
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (hu : Nat.clog n ((top n 14 p)^1000000) ≤ u)
        (q : ℕ) (hq : q ∈ indices 14) :
        Nat.clog n ((top n 14 q)^1000000) ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i he
        subst q
        exact le_min (hU p hq) hu
      · exact hU q hq
    cases he : E[i]? with
    | none => simp [walk, he] at h
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [walk, he, Bool.and_eq_true] at h
      rcases hE _ (List.mem_of_getElem? he) with hu | hv
      · exact ihl (shrink hu) h.1
      · exact ihr (shrink hv) h.2

theorem check_sound {n Z : ℕ} {pos m : ℕ → ℕ} {E : List Edge} {c : Tree}
    (hn : 14 ≤ n) (ht : ∀ p, pos p < 14) (hd : ∀ p, top n 14 p ∣ n-pos p)
    (hm : ∀ s < 13, m (s+1) ≤ m s) (hE : Holds n E) (hcheck : check m Z E c = true) :
    (∑ p ∈ indices 14, m (pos p) * Nat.clog n ((top n 14 p)^1000000)) ≤ Z := by
  apply walk_sound hn ht hd hm hE _ hcheck
  intro p _
  exact Nat.clog_le_of_le_pow (Nat.pow_le_pow_left
    ((Nat.le_of_dvd (by have := ht p; omega : 0 < n-pos p) (hd p)).trans (Nat.sub_le _ _)) _)

end Erdos699.Peaks.Fourteen
