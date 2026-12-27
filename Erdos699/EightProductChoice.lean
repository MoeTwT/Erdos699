module

public import Erdos699.EightProductTree
import all Erdos699.EightProductTree

/-!
# Choosing a different interpolation bound at each leaf

The branch tree is shared. Each leaf may contradict any one of the
lower bounds supplied for the same vector of four exponents.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProductTree
open Nine Nine.Combine

set_option maxHeartbeats 3000000

def inspectAny (R : List Row) (B : List (Quad × ℕ)) : Quad → Branch → Bool
  | U, .tip den L => B.any fun w => check U w.1 w.2 den (terms R L)
  | U, .cut i v a b c d =>
      decide ((fetch R i).C ≤ (fetch R i).value v) &&
      ((v.a == 0 || inspectAny R B ⟨v.a-1,U.b,U.c,U.d⟩ a) &&
      ((v.b == 0 || inspectAny R B ⟨U.a,v.b-1,U.c,U.d⟩ b) &&
      ((v.c == 0 || inspectAny R B ⟨U.a,U.b,v.c-1,U.d⟩ c) &&
       (v.d == 0 || inspectAny R B ⟨U.a,U.b,U.c,v.d-1⟩ d))))

theorem soundAny {R : List Row} {x U : Quad} {B : List (Quad × ℕ)} {t : Branch}
    (h : Valid R x) (hx : x.LE U) (ht : inspectAny R B U t = true) :
    (∀ w ∈ B, w.2 ≤ w.1.dot x) → False := by
  intro hbnd
  induction t generalizing U with
  | tip den L =>
    obtain ⟨w,hw,hf⟩ := List.any_eq_true.mp (show B.any (fun w =>
      check U w.1 w.2 den (terms R L)) = true from ht)
    exact (not_lt_of_ge (hbnd w hw)) (check_sound hx (valid_terms h L) hf)
  | cut i v a b c d ia ib ic id =>
    simp only [inspectAny, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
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
    exact ((not_lt_of_ge (hv.trans (mono _ hl))) (valid_fetch h i)).elim

end Erdos699.Peaks.Eight.ProductTree
