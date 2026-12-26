module

public import Erdos699.NineSharpCover

/-!
# Polynomial bounds and capped rows on one shared tree

Each leaf is checked for every listed position vector. The polynomial
and, when needed, the single capped row used for a contradiction may
vary between position vectors and between leaves. The checker derives
the integer threshold from the polynomial bound, including both
rounding terms.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Multi
open Slots Fourteen

set_option exponentiation.threshold 1000000000

structure Profile where
  m : ℕ → ℕ
  E : ℕ
  B : ℕ

namespace Profile

/-- This is the conclusion supplied by the polynomial certificate. -/
def bound (f : Profile) (n : ℕ) (pos : ℕ → ℕ) : Prop :=
  n^f.E ≤ 2^f.B * ∏ p ∈ indices 9, top n 9 p ^ f.m (pos p)

def lower (f : Profile) (P : Quad) : ℕ :=
  f.E * 1000000 - ((P.map f.m).sum + f.B/100)

theorem lower_le {n : ℕ} {pos : ℕ → ℕ} {f : Profile}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (hb : f.bound n pos) :
    f.lower (Quad.pack pos) ≤ ((Quad.pack pos).map f.m).dot (levels n) := by
  have h := weight_lower (pos:=pos) (m:=f.m) (D:=f.E) (B:=f.B) hn hn9 hb
  clear hn
  change f.E * 1000000 ≤ ((Quad.pack pos).map f.m).dot (levels n) +
    ((Quad.pack pos).map f.m).sum + f.B/100 at h
  unfold lower
  omega

end Profile

/-- The first 32 indices refer to the column-nine envelope. Subsequent
indices refer to the complete column-fourteen edge list in its original order. -/
def baseEdges : List Edge := Envelope.baseEdges ++ Fourteen.edges

private theorem smaller {a b n : ℕ} (h : a ≤ b) (hn : 2^b ≤ n) : 2^a ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hn

theorem baseEdges_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n baseEdges := by
  have hn' := smaller (a:=50000000) (b:=100000000) (by decide) hn
  exact holds_append (Envelope.verified hn hn14) (Fourteen.edges_hold hn' hn14)

def cut0 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨655244,853908,0,878873⟩, 2372470⟩

def cut1 : Combine.Row := ⟨⟨1,1,0,1⟩, ⟨613392,874984,0,904055⟩, 2359600⟩

/-- Strict inequality with threshold one above the known upper bound. -/
def total : Combine.Row := ⟨⟨1,1,1,1⟩, ⟨1000000,1000000,1000000,1000000⟩, 3025001⟩

theorem cut0_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) : cut0.holds (levels n) := by
  have h := Three.cut0_holds hn hn9
  clear hn
  change min (low 9 1000000 n 3) 853908 + min (low 9 1000000 n 7) 878873 +
    min (low 9 1000000 n 2) 655244 < 2372470 at h
  simp only [cut0, Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, Nat.add_zero]
  omega

theorem cut1_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) : cut1.holds (levels n) := by
  have h := Three.cut1_holds hn hn9
  clear hn
  change min (low 9 1000000 n 3) 874984 + min (low 9 1000000 n 7) 904055 +
    min (low 9 1000000 n 2) 613392 < 2359600 at h
  simp only [cut1, Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, Nat.add_zero]
  omega

theorem total_holds {x : Quad} (hs : x.sum ≤ 3025000) : total.holds x := by
  apply Combine.Row.holds_of_linear
  simpa only [total, Quad.dot, one_mul, Quad.sum] using Nat.lt_succ_of_le hs

/-- Only the peaks at 2 and 5 can coincide in the list of 44. The slot
row counts all primes at that position, even for a more general input. -/
def collision (P : Quad) : List Combine.Row :=
  if P.a = P.c then [Combine.Row.slot P P.a 1000000] else []

def rows (P : Quad) (js : List Joint) : List Combine.Row :=
  cut0 :: cut1 :: total :: (collision P ++ Combine.rowsAt P js)

def Verified (js : List Joint) : Prop :=
  ∀ r ∈ js, r.numeric 1000000 100000000 ∧ r.seed.common

theorem rows_hold {n : ℕ} {pos : ℕ → ℕ} {js : List Joint}
    (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hr : NineRestrictions n) (hjs : Verified js) :
    Combine.RowsHold (levels n) (rows (Quad.pack pos) js) := by
  refine Combine.RowsHold.cons (cut0_holds hr.1 hn9)
    (Combine.RowsHold.cons (cut1_holds hr.1 hn9)
      (Combine.RowsHold.cons (total_holds hr.2.1) ?_))
  refine Combine.RowsHold.append ?_ (Combine.rowsAt_sound (P:=Quad.pack pos) hr.1 hn9 ht hd rfl hjs)
  unfold collision
  split
  · exact Combine.RowsHold.cons
      (Combine.Row.holds_slot (D:=1000000) hn9 (ht 2) (by decide) hd) (Combine.RowsHold.nil _)
  · exact Combine.RowsHold.nil _

/-- Check all direct bounds before evaluating the filtered row list. -/
def accepts (fs : List Profile) (js : List Joint) (A P : Quad) : Bool :=
  (fs.any fun f => decide ((P.map f.m).dot A < f.lower P)) ||
    (fs.any fun f => (rows P js).any (Combine.Row.sharp A (P.map f.m) (f.lower P)))

theorem accepts_sound {fs : List Profile} {js : List Joint} {A P x : Quad}
    (hx : x.LE A) (hf : ∀ f ∈ fs, f.lower P ≤ (P.map f.m).dot x)
    (hs : Combine.RowsHold x (rows P js)) (ha : accepts fs js A P = true) : False := by
  simp only [accepts, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at ha
  rcases ha with ⟨f,hf',h⟩ | ⟨f,hf',r,hr,h⟩
  · exact (not_lt_of_ge ((hf f hf').trans (Quad.dot_mono _ hx))) h
  · exact (not_lt_of_ge (hf f hf')) (Combine.Row.sharp_sound hx (hs _ hr) h)

/-- Edge indices are zero based. Missing indices fail the check. -/
def walk (fs : List Profile) (js : List Joint) (ps : List Quad) (es : List Edge) :
    (ℕ → ℕ) → Tree → Bool
  | U, .leaf => ps.all (accepts fs js (Quad.pack U))
  | U, .split i l r =>
    match es[i]? with
    | none => false
    | some (p,q,u,v) =>
      walk fs js ps es (tighten U p u) l && walk fs js ps es (tighten U q v) r

def check (fs : List Profile) (js : List Joint) (ps : List Quad) (es : List Edge) (t : Tree) : Bool :=
  walk fs js ps es (fun _ => 1000000) t

theorem walk_sound {n : ℕ} {U : ℕ → ℕ} {fs : List Profile} {js : List Joint}
    {ps : List Quad} {es : List Edge} {t : Tree} {P : Quad} (hp : P ∈ ps)
    (hf : ∀ f ∈ fs, f.lower P ≤ (P.map f.m).dot (levels n))
    (hs : Combine.RowsHold (levels n) (rows P js))
    (he : Holds n es) (hu : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (hc : walk fs js ps es U t = true) : False := by
  induction t generalizing U with
  | leaf =>
    simp only [walk, List.all_eq_true] at hc
    have hA : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (p:=2) (by decide)).trans (hu 2),
       (Envelope.compare (p:=3) (by decide)).trans (hu 3),
       (Envelope.compare (p:=5) (by decide)).trans (hu 5),
       (Envelope.compare (p:=7) (by decide)).trans (hu 7)⟩
    exact accepts_sound hA hf hs (hc _ hp)
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (h : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i hq
        subst q
        exact le_min (hu p) h
      · exact hu q
    cases hi : es[i]? with
    | none => simp [walk, hi] at hc
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [walk, hi, Bool.and_eq_true] at hc
      rcases he _ (List.mem_of_getElem? hi) with ha | hb
      · exact ihl (shrink ha) hc.1
      · exact ihr (shrink hb) hc.2

/-- To generate an exclusion, supply the polynomial bounds in the same
order as the profiles, the joint certificates, the edge proof, and one
closed Boolean equality checked by the kernel. -/
theorem exclude {n : ℕ} {pos : ℕ → ℕ} {fs : List Profile} {js : List Joint}
    {ps : List Quad} {es : List Edge} {t : Tree}
    (hn14 : 14 ≤ n) (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hr : NineRestrictions n) (hfs : ∀ f ∈ fs, f.bound n pos)
    (hjs : Verified js) (he : Holds n es) (hc : check fs js ps es t = true) :
    Quad.pack pos ∉ ps := by
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  intro hp
  refine walk_sound (t:=t) hp ?_ (rows_hold hn9 ht hd hr hjs) he (Fourteen.level_max hn14 1000000) hc
  intro f hf
  exact Profile.lower_le hr.1 hn9 (hfs f hf)

/-- Transfer the previously checked list of 44 to a new explicit list.
The finite cover obligation can be discharged by kernel reduction. -/
theorem reduce44 {n j : ℕ} {pos : ℕ → ℕ} {removed next : List Quad}
    (hij : 9 < j) (hj : j ≤ n/2) (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) (he : Quad.pack pos ∉ removed)
    (hc : ∀ p ∈ Portfolio.remaining44, p ∈ removed ∨ p ∈ next) :
    Quad.pack pos ∈ next :=
  (hc _ (Portfolio.mem_remaining44 hij hj ht hd hbad hr)).resolve_left he

end Erdos699.Peaks.Nine.Multi
