module

public import Erdos699.NineEnvelope
public import Erdos699.NinePosition
public import Erdos699.NinePoly54

/-!
# A shared exclusion tree for the ninth column

The four positions are ordered by the primes 2, 3, 5 and 7. The same
tree of pair bounds works for all 103 entries. For a repeated position,
the two lower exponents together have capacity one million.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

/-- The position vectors excluded by the degree-54 certificate. -/
def excluded : List Quad := [
  ⟨0,0,1,2⟩, ⟨0,0,2,1⟩, ⟨0,1,1,2⟩, ⟨0,1,2,0⟩, ⟨0,1,2,1⟩, ⟨0,1,2,2⟩,
  ⟨0,1,2,6⟩, ⟨0,1,2,7⟩, ⟨0,1,2,8⟩, ⟨0,1,7,2⟩, ⟨0,1,8,2⟩, ⟨0,2,1,0⟩,
  ⟨0,2,1,1⟩, ⟨0,2,1,2⟩, ⟨0,2,1,6⟩, ⟨0,2,1,7⟩, ⟨0,2,1,8⟩, ⟨0,2,2,1⟩,
  ⟨0,2,7,1⟩, ⟨0,2,8,1⟩, ⟨0,6,1,2⟩, ⟨0,6,2,1⟩, ⟨0,7,1,2⟩, ⟨0,7,2,1⟩,
  ⟨0,8,1,2⟩, ⟨0,8,2,1⟩, ⟨1,0,0,2⟩, ⟨1,0,2,0⟩, ⟨1,0,2,1⟩, ⟨1,0,2,2⟩,
  ⟨1,0,2,5⟩, ⟨1,0,2,6⟩, ⟨1,0,2,7⟩, ⟨1,0,2,8⟩, ⟨1,0,8,2⟩, ⟨1,1,0,2⟩,
  ⟨1,1,2,0⟩, ⟨1,2,0,0⟩, ⟨1,2,0,1⟩, ⟨1,2,0,2⟩, ⟨1,2,0,5⟩, ⟨1,2,0,6⟩,
  ⟨1,2,0,7⟩, ⟨1,2,0,8⟩, ⟨1,2,2,0⟩, ⟨1,2,7,0⟩, ⟨1,2,8,0⟩, ⟨1,5,0,2⟩,
  ⟨1,5,2,0⟩, ⟨1,6,0,2⟩, ⟨1,6,2,0⟩, ⟨1,7,0,2⟩, ⟨1,7,2,0⟩, ⟨1,8,0,2⟩,
  ⟨1,8,2,0⟩, ⟨2,0,0,1⟩, ⟨2,0,1,0⟩, ⟨2,0,1,1⟩, ⟨2,0,1,2⟩, ⟨2,0,1,5⟩,
  ⟨2,0,1,6⟩, ⟨2,0,1,7⟩, ⟨2,0,1,8⟩, ⟨2,0,8,1⟩, ⟨2,1,0,0⟩, ⟨2,1,0,1⟩,
  ⟨2,1,0,2⟩, ⟨2,1,0,5⟩, ⟨2,1,0,6⟩, ⟨2,1,0,7⟩, ⟨2,1,0,8⟩, ⟨2,1,1,0⟩,
  ⟨2,1,8,0⟩, ⟨2,2,0,1⟩, ⟨2,2,1,0⟩, ⟨2,5,0,1⟩, ⟨2,5,1,0⟩, ⟨2,6,0,1⟩,
  ⟨2,6,1,0⟩, ⟨2,7,0,1⟩, ⟨2,7,1,0⟩, ⟨2,8,0,1⟩, ⟨2,8,1,0⟩, ⟨5,1,0,2⟩,
  ⟨5,2,0,1⟩, ⟨6,0,1,2⟩, ⟨6,0,2,1⟩, ⟨6,1,0,2⟩, ⟨6,1,2,0⟩, ⟨6,2,0,1⟩,
  ⟨6,2,1,0⟩, ⟨7,0,1,2⟩, ⟨7,0,2,1⟩, ⟨7,1,0,2⟩, ⟨7,1,2,0⟩, ⟨7,2,0,1⟩,
  ⟨7,2,1,0⟩, ⟨8,0,1,2⟩, ⟨8,0,2,1⟩, ⟨8,1,0,2⟩, ⟨8,1,2,0⟩, ⟨8,2,0,1⟩,
  ⟨8,2,1,0⟩]

private def pick (q : Quad) : ℕ :=
  if q.a = q.b ∨ q.a = q.c ∨ q.a = q.d then q.a
  else if q.b = q.c ∨ q.b = q.d then q.b else q.c

private theorem pick_lt {pos : ℕ → ℕ} (ht : ∀ p, pos p < 9) :
    pick (Quad.pack pos) < 9 := by
  unfold pick
  split
  · exact ht 2
  · split
    · exact ht 3
    · exact ht 5

private def mask (s t : ℕ) : ℕ := if t = s then 1 else 0

private def rest (s t : ℕ) : ℕ := if t = s then 0 else P54.m t

private theorem one_term (s t x : ℕ) :
    P54.m t * x = rest s t * x + P54.m s * (mask s t * x) := by
  by_cases h : t = s <;> simp [mask, rest, h]

private theorem split_dot (s : ℕ) (q u : Quad) :
    (q.map P54.m).dot u =
      (q.map (rest s)).dot u + P54.m s * (q.map (mask s)).dot u := by
  simp only [Quad.dot, Quad.map]
  rw [one_term s q.a u.a, one_term s q.b u.b, one_term s q.c u.c, one_term s q.d u.d]
  simp only [Nat.mul_add]
  omega

private theorem mask_eq (n : ℕ) (pos : ℕ → ℕ) (s : ℕ) :
    ((Quad.pack pos).map (mask s)).dot (levels n) = loadAt n pos s := by
  change (Quad.pack (fun p => mask s (pos p))).dot (Quad.pack (low 9 1000000 n)) = _
  rw [← Quad.pack_dot, loadAt, Finset.sum_filter]
  simp [mask, ite_mul]

private structure Profile where
  other : Quad
  selected : Quad
  coeff : ℕ
  charge : ℕ
deriving DecidableEq

private def profile (q : Quad) : Profile :=
  ⟨q.map (rest (pick q)), q.map (mask (pick q)), P54.m (pick q), (q.map P54.m).sum + 5187/100⟩

private def value (r : Profile) (u : Quad) : ℕ :=
  r.other.dot u + r.coeff * min (r.selected.dot u) 1000000 + r.charge

private theorem value_mono (r : Profile) {u v : Quad} (hu : u.LE v) : value r u ≤ value r v :=
  Nat.add_le_add (Nat.add_le_add (Quad.dot_mono _ hu)
    (Nat.mul_le_mul_left _ (min_le_min (Quad.dot_mono _ hu) le_rfl))) le_rfl

private theorem value_eq {n : ℕ} {pos : ℕ → ℕ} (hn : 9 ≤ n)
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    value (profile (Quad.pack pos)) (levels n) =
      ((Quad.pack pos).map P54.m).dot (levels n) + ((Quad.pack pos).map P54.m).sum + 5187/100 := by
  have hcap : ((Quad.pack pos).map (mask (pick (Quad.pack pos)))).dot (levels n) ≤ 1000000 := by
    rw [mask_eq]
    exact (load_lt hn hd (pick_lt ht)).le
  simp only [value, profile, min_eq_left hcap]
  rw [← split_dot, Nat.add_assoc]

/- Expand the profiles once, independently of the path in the tree. -/
private def table : List Profile := [
  ⟨⟨0,0,63,60⟩,⟨1,1,0,0⟩,72,318⟩, ⟨⟨0,0,60,63⟩,⟨1,1,0,0⟩,72,318⟩,
  ⟨⟨72,0,0,60⟩,⟨0,1,1,0⟩,63,309⟩, ⟨⟨0,63,60,0⟩,⟨1,0,0,1⟩,72,318⟩,
  ⟨⟨72,0,60,0⟩,⟨0,1,0,1⟩,63,309⟩, ⟨⟨72,63,0,0⟩,⟨0,0,1,1⟩,60,306⟩,
  ⟨⟨72,63,0,37⟩,⟨0,0,1,0⟩,60,283⟩, ⟨⟨72,63,0,32⟩,⟨0,0,1,0⟩,60,278⟩,
  ⟨⟨72,63,0,28⟩,⟨0,0,1,0⟩,60,274⟩, ⟨⟨72,63,0,60⟩,⟨0,0,1,0⟩,32,278⟩,
  ⟨⟨72,63,0,60⟩,⟨0,0,1,0⟩,28,274⟩, ⟨⟨0,60,63,0⟩,⟨1,0,0,1⟩,72,318⟩,
  ⟨⟨72,60,0,0⟩,⟨0,0,1,1⟩,63,309⟩, ⟨⟨72,0,63,0⟩,⟨0,1,0,1⟩,60,306⟩,
  ⟨⟨72,60,0,37⟩,⟨0,0,1,0⟩,63,283⟩, ⟨⟨72,60,0,32⟩,⟨0,0,1,0⟩,63,278⟩,
  ⟨⟨72,60,0,28⟩,⟨0,0,1,0⟩,63,274⟩, ⟨⟨72,0,0,63⟩,⟨0,1,1,0⟩,60,306⟩,
  ⟨⟨72,60,0,63⟩,⟨0,0,1,0⟩,32,278⟩, ⟨⟨72,60,0,63⟩,⟨0,0,1,0⟩,28,274⟩,
  ⟨⟨72,37,0,60⟩,⟨0,0,1,0⟩,63,283⟩, ⟨⟨72,37,0,63⟩,⟨0,0,1,0⟩,60,283⟩,
  ⟨⟨72,32,0,60⟩,⟨0,0,1,0⟩,63,278⟩, ⟨⟨72,32,0,63⟩,⟨0,0,1,0⟩,60,278⟩,
  ⟨⟨72,28,0,60⟩,⟨0,0,1,0⟩,63,274⟩, ⟨⟨72,28,0,63⟩,⟨0,0,1,0⟩,60,274⟩,
  ⟨⟨63,0,0,60⟩,⟨0,1,1,0⟩,72,318⟩, ⟨⟨63,0,60,0⟩,⟨0,1,0,1⟩,72,318⟩,
  ⟨⟨0,72,60,0⟩,⟨1,0,0,1⟩,63,309⟩, ⟨⟨63,72,0,0⟩,⟨0,0,1,1⟩,60,306⟩,
  ⟨⟨63,72,0,43⟩,⟨0,0,1,0⟩,60,289⟩, ⟨⟨63,72,0,37⟩,⟨0,0,1,0⟩,60,283⟩,
  ⟨⟨63,72,0,32⟩,⟨0,0,1,0⟩,60,278⟩, ⟨⟨63,72,0,28⟩,⟨0,0,1,0⟩,60,274⟩,
  ⟨⟨63,72,0,60⟩,⟨0,0,1,0⟩,28,274⟩, ⟨⟨0,0,72,60⟩,⟨1,1,0,0⟩,63,309⟩,
  ⟨⟨0,0,60,72⟩,⟨1,1,0,0⟩,63,309⟩, ⟨⟨63,60,0,0⟩,⟨0,0,1,1⟩,72,318⟩,
  ⟨⟨0,60,72,0⟩,⟨1,0,0,1⟩,63,309⟩, ⟨⟨63,0,72,0⟩,⟨0,1,0,1⟩,60,306⟩,
  ⟨⟨63,60,0,43⟩,⟨0,0,1,0⟩,72,289⟩, ⟨⟨63,60,0,37⟩,⟨0,0,1,0⟩,72,283⟩,
  ⟨⟨63,60,0,32⟩,⟨0,0,1,0⟩,72,278⟩, ⟨⟨63,60,0,28⟩,⟨0,0,1,0⟩,72,274⟩,
  ⟨⟨63,0,0,72⟩,⟨0,1,1,0⟩,60,306⟩, ⟨⟨63,60,0,72⟩,⟨0,0,1,0⟩,32,278⟩,
  ⟨⟨63,60,0,72⟩,⟨0,0,1,0⟩,28,274⟩, ⟨⟨63,43,0,60⟩,⟨0,0,1,0⟩,72,289⟩,
  ⟨⟨63,43,0,72⟩,⟨0,0,1,0⟩,60,289⟩, ⟨⟨63,37,0,60⟩,⟨0,0,1,0⟩,72,283⟩,
  ⟨⟨63,37,0,72⟩,⟨0,0,1,0⟩,60,283⟩, ⟨⟨63,32,0,60⟩,⟨0,0,1,0⟩,72,278⟩,
  ⟨⟨63,32,0,72⟩,⟨0,0,1,0⟩,60,278⟩, ⟨⟨63,28,0,60⟩,⟨0,0,1,0⟩,72,274⟩,
  ⟨⟨63,28,0,72⟩,⟨0,0,1,0⟩,60,274⟩, ⟨⟨60,0,0,63⟩,⟨0,1,1,0⟩,72,318⟩,
  ⟨⟨60,0,63,0⟩,⟨0,1,0,1⟩,72,318⟩, ⟨⟨60,72,0,0⟩,⟨0,0,1,1⟩,63,309⟩,
  ⟨⟨0,72,63,0⟩,⟨1,0,0,1⟩,60,306⟩, ⟨⟨60,72,0,43⟩,⟨0,0,1,0⟩,63,289⟩,
  ⟨⟨60,72,0,37⟩,⟨0,0,1,0⟩,63,283⟩, ⟨⟨60,72,0,32⟩,⟨0,0,1,0⟩,63,278⟩,
  ⟨⟨60,72,0,28⟩,⟨0,0,1,0⟩,63,274⟩, ⟨⟨60,72,0,63⟩,⟨0,0,1,0⟩,28,274⟩,
  ⟨⟨60,63,0,0⟩,⟨0,0,1,1⟩,72,318⟩, ⟨⟨60,0,72,0⟩,⟨0,1,0,1⟩,63,309⟩,
  ⟨⟨0,63,72,0⟩,⟨1,0,0,1⟩,60,306⟩, ⟨⟨60,63,0,43⟩,⟨0,0,1,0⟩,72,289⟩,
  ⟨⟨60,63,0,37⟩,⟨0,0,1,0⟩,72,283⟩, ⟨⟨60,63,0,32⟩,⟨0,0,1,0⟩,72,278⟩,
  ⟨⟨60,63,0,28⟩,⟨0,0,1,0⟩,72,274⟩, ⟨⟨60,0,0,72⟩,⟨0,1,1,0⟩,63,309⟩,
  ⟨⟨60,63,0,72⟩,⟨0,0,1,0⟩,28,274⟩, ⟨⟨0,0,72,63⟩,⟨1,1,0,0⟩,60,306⟩,
  ⟨⟨0,0,63,72⟩,⟨1,1,0,0⟩,60,306⟩, ⟨⟨60,43,0,63⟩,⟨0,0,1,0⟩,72,289⟩,
  ⟨⟨60,43,0,72⟩,⟨0,0,1,0⟩,63,289⟩, ⟨⟨60,37,0,63⟩,⟨0,0,1,0⟩,72,283⟩,
  ⟨⟨60,37,0,72⟩,⟨0,0,1,0⟩,63,283⟩, ⟨⟨60,32,0,63⟩,⟨0,0,1,0⟩,72,278⟩,
  ⟨⟨60,32,0,72⟩,⟨0,0,1,0⟩,63,278⟩, ⟨⟨60,28,0,63⟩,⟨0,0,1,0⟩,72,274⟩,
  ⟨⟨60,28,0,72⟩,⟨0,0,1,0⟩,63,274⟩, ⟨⟨43,63,0,60⟩,⟨0,0,1,0⟩,72,289⟩,
  ⟨⟨43,60,0,63⟩,⟨0,0,1,0⟩,72,289⟩, ⟨⟨37,72,0,60⟩,⟨0,0,1,0⟩,63,283⟩,
  ⟨⟨37,72,0,63⟩,⟨0,0,1,0⟩,60,283⟩, ⟨⟨37,63,0,60⟩,⟨0,0,1,0⟩,72,283⟩,
  ⟨⟨37,63,0,72⟩,⟨0,0,1,0⟩,60,283⟩, ⟨⟨37,60,0,63⟩,⟨0,0,1,0⟩,72,283⟩,
  ⟨⟨37,60,0,72⟩,⟨0,0,1,0⟩,63,283⟩, ⟨⟨32,72,0,60⟩,⟨0,0,1,0⟩,63,278⟩,
  ⟨⟨32,72,0,63⟩,⟨0,0,1,0⟩,60,278⟩, ⟨⟨32,63,0,60⟩,⟨0,0,1,0⟩,72,278⟩,
  ⟨⟨32,63,0,72⟩,⟨0,0,1,0⟩,60,278⟩, ⟨⟨32,60,0,63⟩,⟨0,0,1,0⟩,72,278⟩,
  ⟨⟨32,60,0,72⟩,⟨0,0,1,0⟩,63,278⟩, ⟨⟨28,72,0,60⟩,⟨0,0,1,0⟩,63,274⟩,
  ⟨⟨28,72,0,63⟩,⟨0,0,1,0⟩,60,274⟩, ⟨⟨28,63,0,60⟩,⟨0,0,1,0⟩,72,274⟩,
  ⟨⟨28,63,0,72⟩,⟨0,0,1,0⟩,60,274⟩, ⟨⟨28,60,0,63⟩,⟨0,0,1,0⟩,72,274⟩,
  ⟨⟨28,60,0,72⟩,⟨0,0,1,0⟩,63,274⟩]

private theorem table_eq : excluded.map profile = table := by decide +kernel

private def cheapTreeBranch3 : Tree :=
  (.split 4 (.split 23 .leaf .leaf) .leaf)

private def cheapTree : Tree :=
  (.split 9 (.split 10 (.split 3 (.split 0 (.split 1 .leaf .leaf) .leaf)
    (.split 11 cheapTreeBranch3 (.split 5 (.split 23 .leaf .leaf) .leaf)))
    (.split 12 (.split 0 (.split 1 (.split 6 .leaf .leaf) (.split 13 .leaf .leaf))
    (.split 14 (.split 15 .leaf .leaf) .leaf))
    (.split 17 (.split 1 (.split 6 .leaf (.split 2 .leaf .leaf)) (.split 7 .leaf .leaf))
    (.split 18 (.split 7 (.split 2 .leaf .leaf) .leaf)
    (.split 20 (.split 22 .leaf .leaf) .leaf)))))
    (.split 21 (.split 3 (.split 0 (.split 22 .leaf .leaf) .leaf)
    (.split 8 cheapTreeBranch3 (.split 5 (.split 23 .leaf (.split 26 .leaf .leaf)) .leaf)))
    (.split 24 (.split 8 (.split 25 (.split 4 .leaf .leaf) .leaf)
    (.split 26 (.split 5 .leaf .leaf) .leaf))
    (.split 27 (.split 28 (.split 29 .leaf .leaf) .leaf)
    (.split 30 (.split 31 .leaf .leaf) .leaf)))))

private def check (U : Quad) : Bool :=
  table.all fun r => decide (value r U < 181*1000000)

private def walk (E : List Edge) : (ℕ → ℕ) → Tree → Bool
  | U, .leaf => check (Quad.pack U)
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => walk E (tighten U p u) l && walk E (tighten U q v) r

private theorem walk_sound {n : ℕ} {U : ℕ → ℕ} {E : List Edge} {c : Tree} {q : Quad}
    (hq : q ∈ excluded) (hE : Holds n E) (hU : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (h : walk E U c = true) : value (profile q) (levels n) < 181*1000000 := by
  induction c generalizing U with
  | leaf =>
    have hmem : profile q ∈ table := by
      rw [← table_eq]
      exact List.mem_map_of_mem hq
    simp only [walk, check, List.all_eq_true] at h
    have hu : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (p:=2) (by decide)).trans (hU 2),
       (Envelope.compare (p:=3) (by decide)).trans (hU 3),
       (Envelope.compare (p:=5) (by decide)).trans (hU 5),
       (Envelope.compare (p:=7) (by decide)).trans (hU 7)⟩
    exact lt_of_le_of_lt (value_mono _ hu) (of_decide_eq_true (h _ hmem))
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (hu : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i he
        subst q
        exact le_min (hU p) hu
      · exact hU q
    cases he : E[i]? with
    | none => simp [walk, he] at h
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [walk, he, Bool.and_eq_true] at h
      rcases hE _ (List.mem_of_getElem? he) with hu | hv
      · exact ihl (shrink hu) h.1
      · exact ihr (shrink hv) h.2

private theorem computed : walk Envelope.baseEdges (fun _ => 1000000) cheapTree = true := by
  decide +kernel

/-- A failure of the ninth column has none of the 103 listed position vectors. -/
theorem not_excluded {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hn : 2^100000000 ≤ n) : Quad.pack pos ∉ excluded := by
  have hn14 : 14 ≤ n := by clear hn; omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  intro hq
  have hu := walk_sound hq (Envelope.verified hn hn14) (Fourteen.level_max hn14 1000000) computed
  rw [value_eq hn9 ht hd] at hu
  exact (not_lt_of_ge (weight_lower (pos:=pos) (m:=P54.m) hn hn9
    (P54.bound hij hj ht hd hbad))) hu

end Erdos699.Peaks.Nine.Portfolio
