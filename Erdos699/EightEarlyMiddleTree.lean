module

public import Erdos699.EightEarlyLastFiveTree

/-!
# A branching certificate using the arithmetic progression inequalities
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.MiddleTwo
open Slots Nine Fourteen Grid
open LastFive (Branch)

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def inspect (rows : List Cut) (E : List Fourteen.Edge) (f : Quad → Cut → Bool) :
    (ℕ → ℕ) → Branch → Bool
  | U, .tip i => f (Quad.pack U) (fetch rows i)
  | U, .pair i l r =>
    match E[i]? with
    | none => false
    | some (p,q,a,b) => inspect rows E f (tighten U p a) l && inspect rows E f (tighten U q b) r
  | U, .three i a b d l m r =>
    let h := fetch rows i
    decide (h.k ≤ min (a+1) h.x + min (b+1) h.b + min (d+1) h.d) &&
      (inspect rows E f (tighten U 2 a) l &&
        (inspect rows E f (tighten U 3 b) m && inspect rows E f (tighten U 7 d) r))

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

theorem sound {rows : List Cut} {n : ℕ} {E : List Fourteen.Edge} {U : ℕ → ℕ} {t : Branch}
    {f : Quad → Cut → Bool} {P : Prop}
    (hr : Valid rows (levels n).a (levels n).b (levels n).d) (he : Fourteen.Holds n E)
    (finish : ∀ {A r}, (levels n).LE A → Cut.holds r (levels n).a (levels n).b (levels n).d →
      f A r = true → P)
    (hu : Below n U) (hw : inspect rows E f U t = true) : P := by
  induction t generalizing U with
  | tip i =>
    exact finish (A := Quad.pack U) (r := fetch rows i)
      ⟨hu 2 (by decide),hu 3 (by decide),hu 5 (by decide),hu 7 (by decide)⟩
      (valid_fetch hr i) hw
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
    have hh := valid_fetch hr i
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at hw
    have br : (levels n).a ≤ a ∨ (levels n).b ≤ b ∨ (levels n).d ≤ d := by
      unfold Cut.holds at hh
      have hk := hw.1
      omega
    rcases br with ha|hb|hd
    · exact ihl (restrict hu ha) hw.2.1
    · exact ihm (restrict hu hb) hw.2.2.1
    · exact ihr (restrict hu hd) hw.2.2.2

end Erdos699.Peaks.Eight.MiddleTwo
