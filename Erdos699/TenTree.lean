module

public import Erdos699.CapTree

/-!
# A four-prime certificate for the ramp of weights 12, 11, ..., 3

With distinct positions, each pair subtracts at least the smaller of
its two heights. If two positions coincide we use separate estimates
and only need that no pair of heights can both exceed 2350.
-/

@[expose] public section
namespace Erdos699.Peaks.Ten
open CapTree

def reward (a b c d : ℕ) : ℕ :=
  min a b + min a c + min a d + min b c + min b d + min c d

def safe (a b c d : ℕ) : Prop :=
  12*(a+b+c+d)+20 ≤ 33*2400 + reward a b c d ∧
    min a b ≤ 2350 ∧ min a c ≤ 2350 ∧ min a d ≤ 2350 ∧
    min b c ≤ 2350 ∧ min b d ≤ 2350 ∧ min c d ≤ 2350

instance (a b c d : ℕ) : Decidable (safe a b c d) := by unfold safe; infer_instance

private theorem shrink {a b c d A B C D : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hc : c ≤ C) (hd : d ≤ D) (h : safe A B C D) : safe a b c d := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨?_, (min_le_min ha hb).trans h1, (min_le_min ha hc).trans h2,
    (min_le_min ha hd).trans h3, (min_le_min hb hc).trans h4,
    (min_le_min hb hd).trans h5, (min_le_min hc hd).trans h6⟩
  have pair {x y X Y : ℕ} (hx : x ≤ X) (hy : y ≤ Y) :
      min X Y + x + y ≤ min x y + X + Y := by omega
  have hle : reward A B C D + 3*(a+b+c+d) ≤ reward a b c d + 3*(A+B+C+D) := by
    have hab := pair ha hb
    have hac := pair ha hc
    have had := pair ha hd
    have hbc := pair hb hc
    have hbd := pair hb hd
    have hcd := pair hc hd
    unfold reward
    clear h0 h1 h2 h3 h4 h5 h6
    omega
  omega

def lower (u : ℕ → ℕ) (p a : ℕ) (k : ℕ) := if k = p then min (u k) a else u k

def walk (L : List Edge) : ℕ → (ℕ → ℕ) → Tree → Bool
  | 0, _, _ => false
  | _+1, u, .node _ [] => decide (safe (u 2) (u 3) (u 5) (u 7))
  | k+1, u, .node i [left,right] =>
    match L[i]? with
    | none => false
    | some (p,a,q,b) => walk L k (lower u p a) left && walk L k (lower u q b) right
  | _+1, _, _ => false

theorem walk_sound {L : List Edge} {f : ℕ → ℕ} (he : ∀ e ∈ L, holds f e)
    (fuel : ℕ) (u : ℕ → ℕ) (c : Tree) (hb : ∀ k, f k ≤ u k)
    (h : walk L fuel u c = true) : safe (f 2) (f 3) (f 5) (f 7) := by
  induction fuel generalizing u c with
  | zero => simp [walk] at h
  | succ fuel ih =>
    have cap {p a : ℕ} (hp : f p ≤ a) (k : ℕ) : f k ≤ lower u p a k := by
      unfold lower
      split
      · rename_i hw; subst k; exact le_min (hb _) hp
      · exact hb _
    rcases c with ⟨idx,kids⟩
    rcases kids with _ | ⟨left, _ | ⟨right, _ | ⟨other, rest⟩⟩⟩
    · simp only [walk, decide_eq_true_eq] at h
      exact shrink (hb _) (hb _) (hb _) (hb _) h
    · simp [walk] at h
    · cases hs : L[idx]? with
      | none => simp [walk, hs] at h
      | some e =>
        rcases e with ⟨p,a,q,b⟩
        simp only [walk, hs, Bool.and_eq_true] at h
        rcases he _ (List.mem_of_getElem? hs) with hl | hr
        · exact ih _ left (cap hl) h.1
        · exact ih _ right (cap hr) h.2
    · simp [walk] at h

end Erdos699.Peaks.Ten
