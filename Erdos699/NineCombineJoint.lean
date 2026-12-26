module

public import Erdos699.NineCombine

/-!
# From column-nine constraints to checked leaves

A joint row is usable when its prime labels and its position condition
have been checked. Its numerical certificate and common-factor proof
are separate inputs. The same bank of rows can then serve many leaves.
Every leaf uses zero-based row indices and rejects an invalid index.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Combine
open Finset Slots

set_option exponentiation.threshold 1000000000

namespace Row

theorem holds_of_capped {q : Row} {x : Quad} {a b c d : ℕ}
    (ha : min (q.w.a * x.a) q.cap.a ≤ a) (hb : min (q.w.b * x.b) q.cap.b ≤ b)
    (hc : min (q.w.c * x.c) q.cap.c ≤ c) (hd : min (q.w.d * x.d) q.cap.d ≤ d)
    (h : a + b + c + d < q.C) : q.holds x :=
  lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hc) hd) h

theorem holds_of_linear {q : Row} {x : Quad} (h : q.w.dot x < q.C) : q.holds x :=
  holds_of_capped (min_le_left ..) (min_le_left ..) (min_le_left ..) (min_le_left ..) h

theorem holds_of_prime_caps {w cap f : ℕ → ℕ} {C : ℕ}
    (h : (∑ p ∈ indices 9, min (w p * f p) (cap p)) < C) :
    (Row.mk (Quad.pack w) (Quad.pack cap) C).holds (Quad.pack f) := by
  rw [show indices 9 = {2,3,5,7} by decide +kernel] at h
  simpa [holds, value, Quad.pack, Nat.add_assoc] using h

/-- Smaller coefficients or caps, and larger thresholds, preserve a valid row. -/
theorem weaken {u v : Row} {x : Quad} (hv : v.holds x) (hw : u.w.LE v.w)
    (hc : u.cap.LE v.cap) (hC : v.C ≤ u.C) : u.holds x :=
  holds_of_capped
    (min_le_min (Nat.mul_le_mul_right _ hw.1) hc.1)
    (min_le_min (Nat.mul_le_mul_right _ hw.2.1) hc.2.1)
    (min_le_min (Nat.mul_le_mul_right _ hw.2.2.1) hc.2.2.1)
    (min_le_min (Nat.mul_le_mul_right _ hw.2.2.2) hc.2.2.2)
    (lt_of_lt_of_le hv hC)

/-- Simultaneous peaks in one slot give a linear bound. -/
def slot (P : Quad) (t D : ℕ) : Row :=
  ⟨P.map (fun s => if s = t then 1 else 0), ⟨D,D,D,D⟩, D⟩

theorem holds_slot {n D t : ℕ} {pos : ℕ → ℕ} (hn : 9 ≤ n) (ht : t < 9) (hD : 0 < D)
    (hd : ∀ p, top n 9 p ∣ n - pos p) :
    (slot (Quad.pack pos) t D).holds (Quad.pack (low 9 D n)) := by
  apply holds_of_linear
  change (Quad.pack (fun p => if pos p = t then 1 else 0)).dot (Quad.pack (low 9 D n)) < D
  rw [← Quad.pack_dot]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  apply collision_low (lt_of_lt_of_le ht hn) hD
  · intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  · intro p hp
    simpa only [(mem_filter.mp hp).2] using hd p

def empty (C : ℕ) : Row := ⟨⟨0,0,0,0⟩, ⟨0,0,0,0⟩, C⟩

def putAt (u : Quad) (p v : ℕ) : Quad :=
  ⟨if p = 2 then v else u.a, if p = 3 then v else u.b,
   if p = 5 then v else u.c, if p = 7 then v else u.d⟩

/-- Replace an earlier occurrence on a repeated prime. Discarding its
nonnegative contribution is safe even for overlapping sides. -/
def put (q : Row) (p w c : ℕ) : Row := ⟨putAt q.w p w, putAt q.cap p c, q.C⟩

private theorem put_le (q : Row) (p w c : ℕ) (f : ℕ → ℕ) :
    (q.put p w c).value (Quad.pack f) ≤ min (w * f p) c + q.value (Quad.pack f) := by
  by_cases h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7
  · rcases h with rfl | rfl | rfl | rfl <;> simp [put, putAt, value, Quad.pack] <;> omega
  simp only [not_or] at h
  obtain ⟨h₂,h₃,h₅,h₇⟩ := h
  simp [put, putAt, value, Quad.pack, h₂, h₃, h₅, h₇]

def addSide (q : Row) : Side → Row
  | .one a => q.put a.p 1 a.cap
  | .square a => q.put a.p 2 a.cap
  | .two a b => (q.put b.p 1 b.cap).put a.p 1 a.cap

private theorem addSide_C (q : Row) (s : Side) : (q.addSide s).C = q.C := by
  cases s <;> rfl

private theorem addSide_le (q : Row) (s : Side) (f : ℕ → ℕ) :
    (q.addSide s).value (Quad.pack f) ≤ s.value f + q.value (Quad.pack f) := by
  cases s with
  | one a => simpa only [addSide, Side.value, one_mul] using q.put_le a.p 1 a.cap f
  | square a => exact q.put_le a.p 2 a.cap f
  | two a b =>
    have h := ((q.put b.p 1 b.cap).put_le a.p 1 a.cap f).trans
      (Nat.add_le_add_left (q.put_le b.p 1 b.cap f) _)
    simpa only [addSide, Side.value, one_mul, Nat.add_assoc] using h

def ofJoint (r : Joint) : Row := ((empty r.seed.C).addSide r.right).addSide r.left

theorem holds_of_joint {r : Joint} {f : ℕ → ℕ} (hr : r.holds f) :
    (ofJoint r).holds (Quad.pack f) := by
  have h := (((empty r.seed.C).addSide r.right).addSide_le r.left f).trans
    (Nat.add_le_add_left ((empty r.seed.C).addSide_le r.right f) _)
  have hz : (empty r.seed.C).value (Quad.pack f) = 0 := by simp [empty, value]
  rw [hz, Nat.add_zero] at h
  unfold holds ofJoint
  rw [addSide_C, addSide_C]
  exact lt_of_le_of_lt h hr

end Row

def recognized (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

instance (p : ℕ) : Decidable (recognized p) := by unfold recognized; infer_instance

def position (P : Quad) (p : ℕ) : ℕ :=
  if p = 2 then P.a else if p = 3 then P.b else if p = 5 then P.c else P.d

private theorem position_pack (pos : ℕ → ℕ) {p : ℕ} (hp : recognized p) :
    position (Quad.pack pos) p = pos p := by
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-- Every label is checked before consulting the four packed positions. -/
def applies (P : Quad) (r : Joint) : Bool :=
  decide (recognized r.left.first ∧ recognized r.left.last ∧
    recognized r.right.first ∧ recognized r.right.last ∧ r.applicable (position P))

theorem applies_sound {pos : ℕ → ℕ} {r : Joint} (h : applies (Quad.pack pos) r = true) :
    r.applicable pos := by
  simp only [applies, decide_eq_true_eq] at h
  obtain ⟨ha,hb,hc,hd,hr⟩ := h
  unfold Joint.applicable Side.shift at hr ⊢
  rwa [position_pack pos ha, position_pack pos hb, position_pack pos hc, position_pack pos hd] at hr

def RowsHold (x : Quad) (rs : List Row) := ∀ q ∈ rs, q.holds x

theorem RowsHold.nil (x : Quad) : RowsHold x [] := by simp [RowsHold]

theorem RowsHold.cons {x : Quad} {r : Row} {rs : List Row} (hr : r.holds x)
    (hs : RowsHold x rs) : RowsHold x (r :: rs) :=
  List.forall_mem_cons.mpr ⟨hr, hs⟩

theorem RowsHold.append {x : Quad} {rs ss : List Row} (hr : RowsHold x rs)
    (hs : RowsHold x ss) : RowsHold x (rs ++ ss) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (hr q) (hs q)

/-- Indices in a leaf refer to this filtered list, in the original order. -/
def rowsAt (P : Quad) (js : List Joint) : List Row :=
  (js.filter (applies P)).map Row.ofJoint

theorem rowsAt_sound {n : ℕ} {pos : ℕ → ℕ} {P : Quad} {js : List Joint}
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p) (hP : Quad.pack pos = P)
    (hjs : ∀ r ∈ js, r.numeric 1000000 100000000 ∧ r.seed.common) :
    RowsHold (levels n) (rowsAt P js) := by
  subst P
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hm,ha⟩ := List.mem_filter.mp hr
  obtain ⟨hnumeric,hcommon⟩ := hjs r hm
  exact Row.holds_of_joint (r.soundAt hn (by decide) hn9 ht hd hnumeric hcommon (applies_sound ha))

/-- Multiplier followed by zero-based row index. -/
abbrev Pick := ℕ × ℕ

def select (rs : List Row) : List Pick → Option (List Term)
  | [] => some []
  | (k,i) :: ps =>
    match rs[i]?, select rs ps with
    | some q, some ts => some ((k,q) :: ts)
    | _, _ => none

theorem select_sound {x : Quad} {rs : List Row} {ps : List Pick} {ts : List Term}
    (hr : RowsHold x rs) (h : select rs ps = some ts) : ∀ t ∈ ts, t.2.holds x := by
  induction ps generalizing ts with
  | nil =>
    simp only [select, Option.some.injEq] at h
    subst ts
    simp
  | cons a ps ih =>
    obtain ⟨k,i⟩ := a
    cases he : rs[i]? with
    | none => simp [select, he] at h
    | some q =>
      cases hs : select rs ps with
      | none => simp [select, he, hs] at h
      | some us =>
        simp only [select, he, hs, Option.some.injEq] at h
        subst ts
        exact List.forall_mem_cons.mpr ⟨hr q (List.mem_of_getElem? he), ih hs⟩

def leaf (A m : Quad) (L d : ℕ) (rs : List Row) (ps : List Pick) : Bool :=
  match select rs ps with
  | some ts => check A m L d ts
  | none => false

theorem leaf_sound {A x m : Quad} {L d : ℕ} {rs : List Row} {ps : List Pick}
    (hx : x.LE A) (hs : RowsHold x rs) (hL : L ≤ m.dot x)
    (h : leaf A m L d rs ps = true) : False := by
  cases he : select rs ps with
  | none => simp [leaf, he] at h
  | some ts =>
    simp only [leaf, he] at h
    exact (not_le_of_gt (check_sound hx (select_sound hs he) h)) hL

/-- With a polynomial bound, the lower threshold is derived internally.
The position tuple used by the method must be the actual packed tuple. -/
theorem leaf_of_weight {n D B d : ℕ} {pos m : ℕ → ℕ} {P A : Quad}
    {rs : List Row} {ps : List Pick} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n)
    (hP : Quad.pack pos = P) (hw : n^D ≤ 2^B * ∏ p ∈ indices 9, top n 9 p ^ m (pos p))
    (hx : (levels n).LE A) (hs : RowsHold (levels n) rs)
    (h : leaf A (P.map m) (D * 1000000 - ((P.map m).sum + B/100)) d rs ps = true) : False := by
  have hlow := weight_lower (pos := pos) (m := m) hn hn9 hw
  clear hn
  change D * 1000000 ≤ ((Quad.pack pos).map m).dot (levels n) +
    ((Quad.pack pos).map m).sum + B / 100 at hlow
  rw [hP] at hlow
  have hL : D * 1000000 - ((P.map m).sum + B/100) ≤ (P.map m).dot (levels n) := by omega
  exact leaf_sound hx hs hL h

end Erdos699.Peaks.Nine.Combine
