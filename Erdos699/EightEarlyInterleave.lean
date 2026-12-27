module

public import Erdos699.EightEarlyLastFiveTree

/-!
# Combining three-prime estimates on different sets of primes

Each split records which of the four prime powers its three caps use.
The fourth component remains in the weighted sum at every leaf.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Interleave
open Slots Nine Fourteen Grid
open LastFive (Branch)

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

inductive Order where
  | ordinary
  | three
  | seven

def Order.perm : Order → Quad → Quad
  | .ordinary, v => v
  | .three, v => ⟨v.b,v.c,v.d,v.a⟩
  | .seven, v => ⟨v.d,v.c,v.b,v.a⟩

def Order.first : Order → ℕ
  | .ordinary => 2
  | .three => 3
  | .seven => 7

def Order.second : Order → ℕ
  | .ordinary => 3
  | .three => 5
  | .seven => 5

def Order.third : Order → ℕ
  | .ordinary => 7
  | .three => 2
  | .seven => 2

def Condition (o : Order) (r : Cut) (v : Quad) :=
  r.holds (o.perm v).a (o.perm v).b (o.perm v).d

def test (w U : Quad) (o : Order) (r : Cut) (Z : ℕ) :=
  LastFive.test (o.perm w) (o.perm U) r Z

theorem test_le {x U w : Quad} {r : Cut} {o : Order} {Z : ℕ} (hx : x.LE U)
    (hr : Condition o r x) (ht : test w U o r Z = true) : w.dot x ≤ Z := by
  have hu : (o.perm x).LE (o.perm U) := by
    cases o <;> simp only [Order.perm, Quad.LE] at hx ⊢ <;> omega
  have h := LastFive.test_le (w := o.perm w) hu hr ht
  cases o <;> simp only [Order.perm, Quad.dot] at h ⊢ <;> omega

def table (mid : Order) (S : List Cut) (i : ℕ) : Order × Cut :=
  if i < 48 then (.ordinary, fetch LastFive.rows i) else (mid, fetch S (i-48))

theorem table_valid {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n)
    {mid : Order} {S : List Cut}
    (hs : Valid S (mid.perm (levels n)).a (mid.perm (levels n)).b (mid.perm (levels n)).d)
    (i : ℕ) : Condition (table mid S i).1 (table mid S i).2 (levels n) := by
  have hr : Valid LastFive.rows (levels n).a (levels n).b (levels n).d := by
    intro r h
    exact (List.mem_append.mp h).elim (Grid.validA hn hn14 r)
      (Grid.LastSix.validExtraA hn hn14 r)
  unfold table
  split
  · exact valid_fetch hr _
  · exact valid_fetch hs _

def inspect (rows : ℕ → Order × Cut) (E : List Fourteen.Edge) (f : Quad → Order → Cut → Bool) :
    (ℕ → ℕ) → Branch → Bool
  | U, .tip i => f (Quad.pack U) (rows i).1 (rows i).2
  | U, .pair i l r =>
    match E[i]? with
    | none => false
    | some (p,q,a,b) => inspect rows E f (tighten U p a) l && inspect rows E f (tighten U q b) r
  | U, .three i a b d l m r =>
    let o := (rows i).1
    let h := (rows i).2
    decide (h.k ≤ min (a+1) h.x + min (b+1) h.b + min (d+1) h.d) &&
      (inspect rows E f (tighten U o.first a) l &&
        (inspect rows E f (tighten U o.second b) m && inspect rows E f (tighten U o.third d) r))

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

private theorem cover {n a b d : ℕ} {o : Order} {h : Cut} (hh : Condition o h (levels n))
    (hk : h.k ≤ min (a+1) h.x + min (b+1) h.b + min (d+1) h.d) :
    low 9 1000000 n o.first ≤ a ∨ low 9 1000000 n o.second ≤ b ∨
      low 9 1000000 n o.third ≤ d := by
  have br : (o.perm (levels n)).a ≤ a ∨ (o.perm (levels n)).b ≤ b ∨
      (o.perm (levels n)).d ≤ d := by
    unfold Condition Cut.holds at hh
    omega
  cases o <;> exact br

theorem sound {rows : ℕ → Order × Cut} {n : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Branch}
    {f : Quad → Order → Cut → Bool} {P : Prop}
    (hr : ∀ i, Condition (rows i).1 (rows i).2 (levels n)) (he : Fourteen.Holds n E)
    (finish : ∀ {A o r}, (levels n).LE A → Condition o r (levels n) → f A o r = true → P)
    (hu : Below n U) (hw : inspect rows E f U t = true) : P := by
  induction t generalizing U with
  | tip i =>
    exact finish (A := Quad.pack U) (o := (rows i).1) (r := (rows i).2)
      ⟨hu 2 (by decide),hu 3 (by decide),hu 5 (by decide),hu 7 (by decide)⟩ (hr i) hw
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
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at hw
    rcases cover (a:=a) (b:=b) (d:=d) (hr i) hw.1 with ha|hb|hd
    · exact ihl (restrict hu ha) hw.2.1
    · exact ihm (restrict hu hb) hw.2.2.1
    · exact ihr (restrict hu hd) hw.2.2.2

end Erdos699.Peaks.Eight.Interleave
