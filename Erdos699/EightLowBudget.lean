module

public import Erdos699.EightShortBudget
import all Erdos699.EightShortBudget
import Mathlib.Tactic.Ring

/-!
# Lower estimates for the nine short intervals

For an interval with endpoints L/1000 and R/1000, use L for the
contributions from the larger argument and R for the polynomial height.
The same order K is imposed at all four residues. The sixteen inequalities
pair a subset of the first row with the complementary subset of the second.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ShortSpan
open Nine

set_option Elab.async false
set_option maxHeartbeats 4000000

def lowCheck (K L R a b d : ℕ) : Bool :=
  let T := 1000000 * max (1000*a) (max (1000*b+R) (1000*d+2*R)) + 1000000
  decide (
    T ≤ 1000*K*2720000 + L*0 ∧
    T ≤ 1000*K*2005000 + L*610000 ∧
    T ≤ 1000*K*1940000 + L*610000 ∧
    T ≤ 1000*K*1330000 + L*1265000 ∧
    T ≤ 1000*K*2100000 + L*555000 ∧
    T ≤ 1000*K*1450000 + L*1165000 ∧
    T ≤ 1000*K*1350000 + L*1180000 ∧
    T ≤ 1000*K*700000 + L*1820000 ∧
    T ≤ 1000*K*1820000 + L*700000 ∧
    T ≤ 1000*K*1180000 + L*1350000 ∧
    T ≤ 1000*K*1165000 + L*1450000 ∧
    T ≤ 1000*K*555000 + L*2100000 ∧
    T ≤ 1000*K*1265000 + L*1330000 ∧
    T ≤ 1000*K*610000 + L*1940000 ∧
    T ≤ 1000*K*610000 + L*2005000 ∧
    T ≤ 1000*K*0 + L*2720000)

private theorem from_pair {K L T A B X Y : ℕ}
    (h : T ≤ 1000*K*A + L*B) (ha : A ≤ X) (hb : B ≤ Y) :
    T ≤ 1000*K*X + L*Y :=
  h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hb))

theorem low_budget {x y : Quad} (hx : BandBounds x) (hy : BandBounds y)
    {K L R a b d : ℕ} (hv : lowCheck K L R a b d = true) :
    1000000 * max (1000*a) (max (1000*b+R) (1000*d+2*R)) + 1000000 ≤
      min (1000*K*x.a) (L*y.a) + min (1000*K*x.b) (L*y.b) +
      min (1000*K*x.c) (L*y.c) + min (1000*K*x.d) (L*y.d) := by
  unfold BandBounds Quad.sum at hx hy
  unfold lowCheck at hv
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    of_decide_eq_true hv
  apply four_min
  · refine (from_pair (X:=x.a + x.b + x.c + x.d) (Y:=0) h0
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a + x.b + x.c) (Y:=y.d) h1
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a + x.b + x.d) (Y:=y.c) h2
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a + x.b) (Y:=y.c + y.d) h3
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a + x.c + x.d) (Y:=y.b) h4
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a + x.c) (Y:=y.b + y.d) h5
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a + x.d) (Y:=y.b + y.c) h6
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.a) (Y:=y.b + y.c + y.d) h7
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.b + x.c + x.d) (Y:=y.a) h8
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.b + x.c) (Y:=y.a + y.d) h9
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.b + x.d) (Y:=y.a + y.c) h10
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.b) (Y:=y.a + y.c + y.d) h11
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.c + x.d) (Y:=y.a + y.b) h12
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.c) (Y:=y.a + y.b + y.d) h13
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=x.d) (Y:=y.a + y.b + y.c) h14
      (by omega) (by omega)).trans_eq ?_
    ring
  · refine (from_pair (X:=0) (Y:=y.a + y.b + y.c + y.d) h15
      (by omega) (by omega)).trans_eq ?_
    ring

end Erdos699.Peaks.Eight.ShortSpan
