module

public import Erdos699.EightEarlySixTwo

/-!
# Splitting pair and three-prime bounds at the same time

A triple supplies either a three-way split or a correction to a
weighted sum at a leaf. The latter correction uses the minimum of the
three relevant weights.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LastFive
open Slots Nine Fourteen Grid

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def rows := Grid.rowsA ++ Grid.LastSix.extraA

private theorem rows_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  intro r hr
  exact (List.mem_append.mp hr).elim (Grid.validA hn hn14 r)
    (Grid.LastSix.validExtraA hn hn14 r)

def delta (r : Cut) (U : Quad) :=
  min U.a r.x + min U.b r.b + min U.d r.d + 1 - r.k

def test (w U : Quad) (r : Cut) (Z : ℕ) :=
  decide (w.dot U ≤ Z + min w.a (min w.b w.d) * delta r U)

theorem test_le {x U w : Quad} {r : Cut} {Z : ℕ} (hx : x.LE U)
    (hr : r.holds x.a x.b x.d) (ht : test w U r Z = true) : w.dot x ≤ Z := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  let m := min w.a (min w.b w.d)
  have hg : delta r U ≤ (U.a-x.a) + (U.b-x.b) + (U.d-x.d) := by
    unfold delta
    unfold Cut.holds at hr
    omega
  have hs : m * delta r U ≤ w.a*(U.a-x.a) + w.b*(U.b-x.b) + w.d*(U.d-x.d) := by
    refine (Nat.mul_le_mul_left m hg).trans ?_
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (min_le_left _ _))
      (Nat.mul_le_mul_right _ (le_trans (min_le_right _ _) (min_le_left _ _))))
      (Nat.mul_le_mul_right _ (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hu : w.dot U ≤ Z + m * delta r U := of_decide_eq_true ht
  simp only [Nat.mul_sub] at hs
  have ha' := Nat.mul_le_mul_left w.a ha
  have hb' := Nat.mul_le_mul_left w.b hb
  have hc' := Nat.mul_le_mul_left w.c hc
  have hd' := Nat.mul_le_mul_left w.d hd
  unfold Quad.dot at hu ⊢
  omega

inductive Branch where
  | tip (row : ℕ)
  | pair (edge : ℕ) (left right : Branch)
  | three (row a b d : ℕ) (left middle right : Branch)

def inspect (E : List Fourteen.Edge) (f : Quad → Cut → Bool) :
    (ℕ → ℕ) → Branch → Bool
  | U, .tip i => f (Quad.pack U) (fetch rows i)
  | U, .pair i l r =>
    match E[i]? with
    | none => false
    | some (p,q,a,b) => inspect E f (tighten U p a) l && inspect E f (tighten U q b) r
  | U, .three i a b d l m r =>
    let h := fetch rows i
    decide (h.k ≤ min (a+1) h.x + min (b+1) h.b + min (d+1) h.d) &&
      (inspect E f (tighten U 2 a) l &&
        (inspect E f (tighten U 3 b) m && inspect E f (tighten U 7 d) r))

def Below (n : ℕ) (U : ℕ → ℕ) :=
  ∀ q, 0 < q → low 9 1000000 n q ≤ U q

private theorem restrict {n p u : ℕ} {U : ℕ → ℕ} (hu : Below n U)
    (h : low 9 1000000 n p ≤ u) : Below n (tighten U p u) := by
  intro q hq
  unfold tighten
  split
  · rename_i heq
    subst q
    exact le_min (hu p hq) h
  exact hu q hq

private theorem restrict_edge {n p u : ℕ} {U : ℕ → ℕ} (hu : Below n U)
    (h : Fourteen.level 1000000 n p ≤ u) : Below n (tighten U p u) := by
  intro q hq
  unfold tighten
  split
  · rename_i heq
    subst q
    exact le_min (hu p hq) ((Envelope.compare hq).trans h)
  exact hu q hq

theorem sound {n : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Branch}
    {f : Quad → Cut → Bool} {P : Prop}
    (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) (he : Fourteen.Holds n E)
    (finish : ∀ {A r}, (levels n).LE A → Cut.holds r (levels n).a (levels n).b (levels n).d →
      f A r = true → P)
    (hu : Below n U) (hw : inspect E f U t = true) : P := by
  induction t generalizing U with
  | tip i =>
    exact finish (A := Quad.pack U) (r := fetch rows i)
      ⟨hu 2 (by decide),hu 3 (by decide),hu 5 (by decide),hu 7 (by decide)⟩
      (valid_fetch (rows_hold hn hn14) i) hw
  | pair i l r ihl ihr =>
    cases hi : E[i]? with
    | none => simp [inspect,hi] at hw
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [inspect,hi,Bool.and_eq_true] at hw
      rcases he _ (List.mem_of_getElem? hi) with h|h
      · exact ihl (restrict_edge hu h) hw.1
      · exact ihr (restrict_edge hu h) hw.2
  | three i a b d l m r ihl ihm ihr =>
    have hh := valid_fetch (rows_hold hn hn14) i
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at hw
    have br : (levels n).a ≤ a ∨ (levels n).b ≤ b ∨ (levels n).d ≤ d := by
      unfold Cut.holds at hh
      have hk := hw.1
      clear hn
      omega
    rcases br with ha|hb|hd
    · exact ihl (restrict hu ha) hw.2.1
    · exact ihm (restrict hu hb) hw.2.2.1
    · exact ihr (restrict hu hd) hw.2.2.2

end Erdos699.Peaks.Eight.LastFive
