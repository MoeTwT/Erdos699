module

public import Erdos699.EightProductTree
import all Erdos699.EightProductTree

/-!
# Box certificates for two simultaneous lower bounds

Each leaf chooses one of two linear forms and supplies an upper bound
for it by a nonnegative combination of capped inequalities.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.TwoProductTree
open Nine Nine.Combine ProductTree

set_option maxHeartbeats 2000000
set_option Elab.async false

inductive ProofTree where
  | tip (second : Bool) (den : ℕ) (L : List (ℕ × ℕ))
  | cut (i : ℕ) (v : Quad) (a b c d : ProofTree)

def inspect (R : List Row) (m p : Quad) (Z Y : ℕ) : Quad → ProofTree → Bool
  | U, .tip false den L => check U m Z den (terms R L)
  | U, .tip true den L => check U p Y den (terms R L)
  | U, .cut i v a b c d =>
      decide ((fetch R i).C ≤ (fetch R i).value v) &&
      ((v.a == 0 || inspect R m p Z Y ⟨v.a-1,U.b,U.c,U.d⟩ a) &&
      ((v.b == 0 || inspect R m p Z Y ⟨U.a,v.b-1,U.c,U.d⟩ b) &&
      ((v.c == 0 || inspect R m p Z Y ⟨U.a,U.b,v.c-1,U.d⟩ c) &&
       (v.d == 0 || inspect R m p Z Y ⟨U.a,U.b,U.c,v.d-1⟩ d))))

theorem sound {R : List Row} {x U m p : Quad} {Z Y : ℕ} {t : ProofTree}
    (h : Valid R x) (hx : x.LE U) (ht : inspect R m p Z Y U t = true) :
    m.dot x < Z ∨ p.dot x < Y := by
  induction t generalizing U with
  | tip which den L =>
    cases which with
    | false => exact Or.inl (check_sound hx (ProductTree.valid_terms h L) ht)
    | true => exact Or.inr (check_sound hx (ProductTree.valid_terms h L) ht)
  | cut i v a b c d ia ib ic id =>
    simp only [inspect, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    obtain ⟨hv,ha,hb,hc,hd⟩ := ht
    by_cases ha' : x.a < v.a
    · exact ia (U:=⟨v.a-1,U.b,U.c,U.d⟩) ⟨Nat.le_sub_one_of_lt ha', hx.2⟩ (ha.resolve_left (by omega))
    by_cases hb' : x.b < v.b
    · exact ib (U:=⟨U.a,v.b-1,U.c,U.d⟩) ⟨hx.1,Nat.le_sub_one_of_lt hb',hx.2.2⟩ (hb.resolve_left (by omega))
    by_cases hc' : x.c < v.c
    · exact ic (U:=⟨U.a,U.b,v.c-1,U.d⟩) ⟨hx.1,hx.2.1,Nat.le_sub_one_of_lt hc',hx.2.2.2⟩ (hc.resolve_left (by omega))
    by_cases hd' : x.d < v.d
    · exact id (U:=⟨U.a,U.b,U.c,v.d-1⟩) ⟨hx.1,hx.2.1,hx.2.2.1,Nat.le_sub_one_of_lt hd'⟩ (hd.resolve_left (by omega))
    have hl : v.LE x := ⟨le_of_not_gt ha',le_of_not_gt hb',le_of_not_gt hc',le_of_not_gt hd'⟩
    exact ((not_lt_of_ge (hv.trans (ProductTree.mono _ hl))) (valid_fetch h i)).elim

end Erdos699.Peaks.Eight.TwoProductTree
