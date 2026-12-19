module

public import Erdos699.Peaks

/-!
# A checker for sums of local heights

An edge (p,a,q,b) means the height at p is at most a or the height at q
is at most b. A branch splits on a listed edge. The two descendants
record only the bounds already obtained on that branch.
-/

@[expose] public section
namespace Erdos699.Peaks.CapTree
open Finset

abbrev Edge := ℕ × ℕ × ℕ × ℕ

def holds (f : ℕ → ℕ) (e : Edge) : Prop := f e.1 ≤ e.2.1 ∨ f e.2.2.1 ≤ e.2.2.2

inductive Tree where
  | node (idx : ℕ) (children : List Tree)

def Tree.leaf : Tree := .node 0 []

def Tree.split (idx : ℕ) (left right : Tree) : Tree := .node idx [left,right]

abbrev Bounds := List (ℕ × ℕ)

def cap (B : Bounds) (p a : ℕ) : Bounds :=
  B.map fun x => (x.1, if x.1 = p then min x.2 a else x.2)

def walk (L : List Edge) (T : ℕ) : ℕ → Bounds → Tree → Bool
  | 0, _, _ => false
  | _+1, B, .node _ [] => decide ((B.map Prod.snd).sum ≤ T)
  | f+1, B, .node i [left,right] =>
    match L[i]? with
    | none => false
    | some (p,a,q,b) => walk L T f (cap B p a) left && walk L T f (cap B q b) right
  | _+1, _, _ => false

def check (L : List Edge) (T : ℕ) (B : Bounds) (c : Tree) : Bool := walk L T 64 B c

private theorem sum_mono {B : Bounds} {f : ℕ → ℕ} (h : ∀ x ∈ B, f x.1 ≤ x.2) :
    (B.map fun x => f x.1).sum ≤ (B.map Prod.snd).sum := by
  induction B with
  | nil => exact le_rfl
  | cons x B ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem cap_ok {B : Bounds} {f : ℕ → ℕ} {p a : ℕ}
    (h : ∀ x ∈ B, f x.1 ≤ x.2) (hp : f p ≤ a) :
    ∀ x ∈ cap B p a, f x.1 ≤ x.2 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  dsimp only
  split
  · rename_i he
    exact le_min (h y hy) (he.symm ▸ hp)
  · exact h y hy

private theorem walk_sound {L : List Edge} {T : ℕ} {f : ℕ → ℕ}
    (he : ∀ e ∈ L, holds f e) (fuel : ℕ) (B : Bounds) (c : Tree)
    (hb : ∀ x ∈ B, f x.1 ≤ x.2) (h : walk L T fuel B c = true) :
    (B.map fun x => f x.1).sum ≤ T := by
  induction fuel generalizing B c with
  | zero => simp [walk] at h
  | succ fuel ih =>
    rcases c with ⟨idx,kids⟩
    rcases kids with _ | ⟨left, _ | ⟨right, _ | ⟨other, rest⟩⟩⟩
    · simp only [walk, decide_eq_true_eq] at h
      exact (sum_mono hb).trans h
    · simp [walk] at h
    · cases hm : L[idx]? with
      | none => simp [walk, hm] at h
      | some e =>
        rcases e with ⟨p,a,q,b⟩
        simp only [walk, hm, Bool.and_eq_true] at h
        rcases he _ (List.mem_of_getElem? hm) with hl | hr
        · simpa only [cap, List.map_map, Function.comp_def] using
            ih (cap B p a) left (cap_ok hb hl) h.1
        · simpa only [cap, List.map_map, Function.comp_def] using
            ih (cap B q b) right (cap_ok hb hr) h.2
    · simp [walk] at h

theorem check_sound {L : List Edge} {T : ℕ} {f : ℕ → ℕ}
    (he : ∀ e ∈ L, holds f e) (B : Bounds) (c : Tree)
    (hb : ∀ x ∈ B, f x.1 ≤ x.2) (h : check L T B c = true) :
    (B.map fun x => f x.1).sum ≤ T :=
  walk_sound he 64 B c hb h

def initial (ps : List ℕ) (b : ℕ) := ps.map fun p => (p,b)

theorem sum_bound {i b T : ℕ} {L : List Edge} {ps : List ℕ} {f : ℕ → ℕ} {c : Tree}
    (hs : ps.Nodup ∧ ps.toFinset = indices i) (hm : ∀ p, f p ≤ b)
    (he : ∀ e ∈ L, holds f e) (h : check L T (initial ps b) c = true) :
    ∑ p ∈ indices i, f p ≤ T := by
  have hh : ∀ x ∈ initial ps b, f x.1 ≤ x.2 := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact hm p
  have hu := check_sound he _ _ hh h
  rw [← hs.2, List.sum_toFinset f hs.1]
  simpa only [initial, List.map_map, Function.comp_def] using hu

end Erdos699.Peaks.CapTree
