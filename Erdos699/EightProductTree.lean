module

public import Erdos699.NineCombine

/-!
# A box certificate for overlapping capped inequalities

A branch gives a lower corner forbidden by one row. At least one positive
coordinate must drop below that corner. At a leaf any nonnegative rational
combination of rows can be used, with the denominator checked in the kernel.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProductTree
open Nine Nine.Combine

set_option maxHeartbeats 3000000

def fetch (R : List Row) (i : ℕ) : Row :=
  R[i]?.getD ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,1⟩

def Valid (R : List Row) (x : Quad) := ∀ r ∈ R, r.holds x

theorem valid_fetch {R : List Row} {x : Quad} (h : Valid R x) (i : ℕ) :
    (fetch R i).holds x := by
  unfold fetch
  cases hi : R[i]? with
  | some r => exact h r (List.mem_of_getElem? hi)
  | none => simp [Row.holds, Row.value]

def terms (R : List Row) (L : List (ℕ × ℕ)) : List Term :=
  L.map fun z => (z.1, fetch R z.2)

private theorem valid_terms {R : List Row} {x : Quad} (h : Valid R x) (L : List (ℕ × ℕ)) :
    ∀ t ∈ terms R L, t.2.holds x := by
  intro t ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  exact valid_fetch h _

private theorem mono (r : Row) {U x : Quad} (h : U.LE x) : r.value U ≤ r.value x := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (min_le_min (Nat.mul_le_mul_left _ h.1) le_rfl)
    (min_le_min (Nat.mul_le_mul_left _ h.2.1) le_rfl))
    (min_le_min (Nat.mul_le_mul_left _ h.2.2.1) le_rfl))
    (min_le_min (Nat.mul_le_mul_left _ h.2.2.2) le_rfl)

inductive Branch where
  | tip (den : ℕ) (L : List (ℕ × ℕ))
  | cut (i : ℕ) (v : Quad) (a b c d : Branch)

def inspect (R : List Row) (m : Quad) (Z : ℕ) : Quad → Branch → Bool
  | U, .tip den L => check U m Z den (terms R L)
  | U, .cut i v a b c d =>
      decide ((fetch R i).C ≤ (fetch R i).value v) &&
      ((v.a == 0 || inspect R m Z ⟨v.a-1,U.b,U.c,U.d⟩ a) &&
      ((v.b == 0 || inspect R m Z ⟨U.a,v.b-1,U.c,U.d⟩ b) &&
      ((v.c == 0 || inspect R m Z ⟨U.a,U.b,v.c-1,U.d⟩ c) &&
       (v.d == 0 || inspect R m Z ⟨U.a,U.b,U.c,v.d-1⟩ d))))

theorem sound {R : List Row} {x U m : Quad} {Z : ℕ} {t : Branch}
    (h : Valid R x) (hx : x.LE U) (ht : inspect R m Z U t = true) :
    m.dot x < Z := by
  induction t generalizing U with
  | tip den L => exact check_sound hx (valid_terms h L) ht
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
    exact ((not_lt_of_ge (hv.trans (mono _ hl))) (valid_fetch h i)).elim

end Erdos699.Peaks.Eight.ProductTree
