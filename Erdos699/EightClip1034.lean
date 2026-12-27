module

public import Erdos699.EightEarlySixCaps

/-!
# Four-coordinate bounds from truncated inequalities

For each row, a point satisfies an upper bound for the sum of its
coordinates after truncation. A split supplies four thresholds. Their
truncated sum forces at least one of the four coordinates below its
threshold. Leaves can also use a weighted version of a row directly.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Clips
open Nine

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1000000000

structure Row where
  p : Quad
  k : ℕ

def Row.value (r : Row) (x : Quad) : ℕ :=
  min x.a r.p.a + min x.b r.p.b + min x.c r.p.c + min x.d r.p.d

def Row.holds (r : Row) (x : Quad) : Prop := r.value x < r.k

def Good (L : List Row) (x : Quad) : Prop := ∀ r ∈ L, r.holds x

def fetch (L : List Row) (i : ℕ) : Row := L[i]?.getD ⟨⟨0,0,0,0⟩,1⟩

theorem get {L : List Row} {x : Quad} (h : Good L x) (i : ℕ) : (fetch L i).holds x := by
  unfold fetch
  cases hi : L[i]? with
  | some r => exact h r (List.mem_of_getElem? hi)
  | none => simp [Row.holds, Row.value]

theorem append {L R : List Row} {x : Quad} (hl : Good L x) (hr : Good R x) :
    Good (L ++ R) x := by
  intro r h
  exact (List.mem_append.mp h).elim (hl r) (hr r)

theorem ofA {L : List Grid.Cut} {x : Quad}
    (h : Grid.Valid L x.a x.b x.d) (i : ℕ) :
    let r := Grid.fetch L i
    (Row.mk ⟨r.x,r.b,0,r.d⟩ r.k).holds x := by
  simpa only [Row.holds, Row.value, Nat.min_zero, Nat.add_zero, Grid.Cut.holds] using
    Grid.valid_fetch h i

theorem ofC {L : List Grid.Cut} {x : Quad}
    (h : Grid.Valid L x.c x.b x.d) (i : ℕ) :
    let r := Grid.fetch L i
    (Row.mk ⟨0,r.b,r.x,r.d⟩ r.k).holds x := by
  have hh := Grid.valid_fetch h i
  simp only [Row.holds, Row.value, Nat.min_zero, Nat.zero_add, Grid.Cut.holds] at hh ⊢
  omega

theorem ofH {L : List Grid.Cut} {x : Quad}
    (h : Grid.Valid L 0 x.b x.d) (i : ℕ) :
    let r := Grid.fetch L i
    (Row.mk ⟨0,r.b,0,r.d⟩ r.k).holds x := by
  simpa only [Row.holds, Row.value, Nat.min_zero, Nat.zero_min, Nat.add_zero, Grid.Cut.holds] using
    Grid.valid_fetch h i

theorem below {r : Row} {x y : Quad} (h : r.holds x) (hu : r.k ≤ r.value y) :
    x.a < y.a ∨ x.b < y.b ∨ x.c < y.c ∨ x.d < y.d := by
  by_contra! ht
  obtain ⟨ha,hb,hc,hd⟩ := ht
  exact (not_le_of_gt h) (hu.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (min_le_min_right _ ha) (min_le_min_right _ hb)) (min_le_min_right _ hc))
      (min_le_min_right _ hd)))

private theorem room {x u c w l : ℕ} (hx : x ≤ u) (hl : c = 0 ∨ l ≤ w) :
    w*x + l*min u c ≤ w*u + l*min x c := by
  rcases hl with h|h
  · simp only [h,min_zero,mul_zero,Nat.add_zero]
    exact Nat.mul_le_mul_left _ hx
  have ht : min u c - min x c ≤ u-x := by omega
  have hh := Nat.mul_le_mul h ht
  rw [Nat.mul_sub, Nat.mul_sub] at hh
  have hw := Nat.mul_le_mul_left w hx
  omega

def tight (r : Row) (w u : Quad) (l Z : ℕ) : Bool :=
  decide ((r.p.a = 0 ∨ l ≤ w.a) ∧ (r.p.b = 0 ∨ l ≤ w.b) ∧
    (r.p.c = 0 ∨ l ≤ w.c) ∧ (r.p.d = 0 ∨ l ≤ w.d) ∧
    w.dot u + l*(r.k-1) ≤ Z + l*r.value u)

theorem tight_bound {r : Row} {w x u : Quad} {l Z : ℕ} (hx : x.LE u) (hr : r.holds x)
    (ht : tight r w u l Z = true) : w.dot x ≤ Z := by
  obtain ⟨ha,hb,hc,hd⟩ := hx
  obtain ⟨a,b,c,d,h⟩ := of_decide_eq_true ht
  have hh := Nat.mul_le_mul_left l (show r.value x ≤ r.k-1 by exact Nat.le_sub_one_of_lt hr)
  have ea := room ha a
  have eb := room hb b
  have ec := room hc c
  have ed := room hd d
  simp only [Quad.dot,Row.value,Nat.mul_add] at h hh ⊢
  omega

inductive Tree where
  | leaf
  | tip (i l : ℕ)
  | split (i : ℕ) (y : Quad) (a b c d : Tree)

def check (L : List Row) (w : Quad) (Z : ℕ) (done : Quad → Bool) : Tree → Quad → Bool
  | .leaf, u => done u
  | .tip i l, u => tight (fetch L i) w u l Z
  | .split i y a b c d, u =>
    decide ((fetch L i).k ≤ (fetch L i).value y) &&
    (y.a == 0 || check L w Z done a {u with a := y.a-1}) &&
    (y.b == 0 || check L w Z done b {u with b := y.b-1}) &&
    (y.c == 0 || check L w Z done c {u with c := y.c-1}) &&
    (y.d == 0 || check L w Z done d {u with d := y.d-1})

theorem sound {L : List Row} {w x u : Quad} {Z : ℕ} {done : Quad → Bool} {t : Tree}
    (hl : Good L x) (he : ∀ v, x.LE v → done v = true → w.dot x ≤ Z)
    (hx : x.LE u) (h : check L w Z done t u = true) : w.dot x ≤ Z := by
  induction t generalizing u with
  | leaf => exact he u hx h
  | tip i l => exact tight_bound hx (get hl i) (l:=l) h
  | split i y a b c d ia ib ic id =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hm,ha⟩,hb⟩,hc⟩,hd⟩ := h
    obtain ⟨pa,pb,pc,pd⟩ := hx
    rcases below (get hl i) hm with e|e|e|e
    · exact ia (u:={u with a := y.a-1}) ⟨Nat.le_sub_one_of_lt e,pb,pc,pd⟩
        (ha.resolve_left (by omega))
    · exact ib (u:={u with b := y.b-1}) ⟨pa,Nat.le_sub_one_of_lt e,pc,pd⟩
        (hb.resolve_left (by omega))
    · exact ic (u:={u with c := y.c-1}) ⟨pa,pb,Nat.le_sub_one_of_lt e,pd⟩
        (hc.resolve_left (by omega))
    · exact id (u:={u with d := y.d-1}) ⟨pa,pb,pc,Nat.le_sub_one_of_lt e⟩
        (hd.resolve_left (by omega))

end Erdos699.Peaks.Eight.Clips
