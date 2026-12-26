module

public import Erdos699.NineMultiCover

/-!
# Branch certificates for a single position tuple

Edges give two upper bounds in the alternative. A row cut at B excludes
every point at least B in all four coordinates, so it gives up to four
alternative bounds. A coordinate with Bᵢ = 0 cannot decrease further.
Each leaf uses the direct polynomial test or one sharp capped row.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Branch
open Slots

set_option exponentiation.threshold 1000000000

inductive Tree where
  | leaf
  | edge (i : ℕ) (l r : Tree)
  | cut (i : ℕ) (B : Quad) (a b c d : Tree)

def initial : Quad := ⟨1000000,1000000,1000000,1000000⟩

def shrink (U : Quad) (p v : ℕ) : Quad :=
  match p with
  | 2 => ⟨min U.a v,U.b,U.c,U.d⟩
  | 3 => ⟨U.a,min U.b v,U.c,U.d⟩
  | 5 => ⟨U.a,U.b,min U.c v,U.d⟩
  | 7 => ⟨U.a,U.b,U.c,min U.d v⟩
  | _ => U

/-- Both lists use zero-based indexing. A cut indexes the filtered rows for P.
The four children correspond to primes 2, 3, 5 and 7 in that order. -/
def walk (fs : List Multi.Profile) (js : List Joint) (P : Quad) (es : List Fourteen.Edge) :
    Quad → Tree → Bool
  | U, .leaf => Multi.accepts fs js U P
  | U, .edge i l r =>
    match es[i]? with
    | none => false
    | some (p,q,u,v) =>
      decide (Combine.recognized p ∧ Combine.recognized q) &&
        (walk fs js P es (shrink U p u) l && walk fs js P es (shrink U q v) r)
  | U, .cut i B a b c d =>
    match (Multi.rows P js)[i]? with
    | none => false
    | some r =>
      decide (r.C ≤ r.value B) &&
        ((decide (B.a = 0) || walk fs js P es (shrink U 2 (B.a-1)) a) &&
        ((decide (B.b = 0) || walk fs js P es (shrink U 3 (B.b-1)) b) &&
        ((decide (B.c = 0) || walk fs js P es (shrink U 5 (B.c-1)) c) &&
         (decide (B.d = 0) || walk fs js P es (shrink U 7 (B.d-1)) d))))

def check (fs : List Multi.Profile) (js : List Joint) (P : Quad) (es : List Fourteen.Edge)
    (t : Tree) : Bool :=
  walk fs js P es initial t

private theorem shrink_le {n p v : ℕ} {U : Quad} (hu : (levels n).LE U)
    (hp : Combine.recognized p) (hv : Fourteen.level 1000000 n p ≤ v) :
    (levels n).LE (shrink U p v) := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨le_min hu.1 ((Envelope.compare (p:=2) (by decide)).trans hv), hu.2⟩
  · exact ⟨hu.1, le_min hu.2.1 ((Envelope.compare (p:=3) (by decide)).trans hv), hu.2.2⟩
  · exact ⟨hu.1, hu.2.1, le_min hu.2.2.1 ((Envelope.compare (p:=5) (by decide)).trans hv),
      hu.2.2.2⟩
  · exact ⟨hu.1, hu.2.1, hu.2.2.1,
      le_min hu.2.2.2 ((Envelope.compare (p:=7) (by decide)).trans hv)⟩

/-- The cap on each summand preserves monotonicity, including zero weights. -/
theorem cut_excludes {r : Combine.Row} {x B : Quad} (hr : r.holds x)
    (hb : r.C ≤ r.value B) : ¬ B.LE x := by
  intro hx
  have hm : r.value B ≤ r.value x :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (min_le_min (Nat.mul_le_mul_left _ hx.1) le_rfl)
      (min_le_min (Nat.mul_le_mul_left _ hx.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hx.2.2.1) le_rfl))
      (min_le_min (Nat.mul_le_mul_left _ hx.2.2.2) le_rfl)
  exact (not_lt_of_ge (hb.trans hm)) hr

private theorem lower_bound {k x : ℕ} {test : Bool} (hc : k = 0 ∨ test = true)
    (h : x ≤ k-1 → test = true → False) : k ≤ x := by
  rcases hc with rfl | ht
  · exact Nat.zero_le _
  · by_contra hn
    exact h (by omega) ht

theorem walk_sound {n : ℕ} {fs : List Multi.Profile} {js : List Joint} {P U : Quad}
    {es : List Fourteen.Edge} {t : Tree}
    (hf : ∀ f ∈ fs, f.lower P ≤ (P.map f.m).dot (levels n))
    (hs : Combine.RowsHold (levels n) (Multi.rows P js)) (he : Fourteen.Holds n es)
    (hu : (levels n).LE U) (hc : walk fs js P es U t = true) : False := by
  induction t generalizing U with
  | leaf => exact Multi.accepts_sound hu hf hs hc
  | edge i l r ihl ihr =>
    cases hi : es[i]? with
    | none => simp [walk, hi] at hc
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [walk, hi, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hp,hq⟩,hl,hr⟩ := hc
      rcases he _ (List.mem_of_getElem? hi) with ha | hb
      · exact ihl (shrink_le hu hp ha) hl
      · exact ihr (shrink_le hu hq hb) hr
  | cut i B a b c d iha ihb ihc ihd =>
    cases hi : (Multi.rows P js)[i]? with
    | none => simp [walk, hi] at hc
    | some r =>
      simp only [walk, hi, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hr,ha,hb,hc,hd⟩ := hc
      apply cut_excludes (hs _ (List.mem_of_getElem? hi)) hr
      refine ⟨lower_bound ha ?_, lower_bound hb ?_, lower_bound hc ?_, lower_bound hd ?_⟩
      · intro h
        exact iha (U:=shrink U 2 (B.a-1)) ⟨le_min hu.1 h, hu.2⟩
      · intro h
        exact ihb (U:=shrink U 3 (B.b-1)) ⟨hu.1, le_min hu.2.1 h, hu.2.2⟩
      · intro h
        exact ihc (U:=shrink U 5 (B.c-1)) ⟨hu.1, hu.2.1, le_min hu.2.2.1 h, hu.2.2.2⟩
      · intro h
        exact ihd (U:=shrink U 7 (B.d-1)) ⟨hu.1, hu.2.1, hu.2.2.1, le_min hu.2.2.2 h⟩

/-- A checked tree excludes its one prescribed position vector. -/
theorem exclude {n : ℕ} {pos : ℕ → ℕ} {fs : List Multi.Profile} {js : List Joint}
    {P : Quad} {es : List Fourteen.Edge} {t : Tree}
    (hn14 : 14 ≤ n) (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hr : NineRestrictions n) (hfs : ∀ f ∈ fs, f.bound n pos)
    (hjs : Multi.Verified js) (he : Fourteen.Holds n es) (hc : check fs js P es t = true) :
    Quad.pack pos ≠ P := by
  intro hP
  subst P
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  have hm := levels_max hn9
  have hu : (levels n).LE initial :=
    ⟨hm.1.trans (by decide), hm.2.1.trans (by decide), hm.2.2.1.trans (by decide),
      hm.2.2.2.trans (by decide)⟩
  refine walk_sound (fs:=fs) (t:=t) ?_ (Multi.rows_hold hn9 ht hd hr hjs) he hu hc
  intro f hf
  exact Multi.Profile.lower_le hr.1 hn9 (hfs f hf)

end Erdos699.Peaks.Nine.Branch
