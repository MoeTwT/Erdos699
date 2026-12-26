module

public import Erdos699.SevenFloorTerms

/-!
# A finite test for rational floor inequalities

Up to the last cutoff it suffices to inspect the jumps of the positive terms
and the three individual floors in the carry test. Beyond that point the
linear slopes and the sum of the negative weights suffice.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic

namespace Sweep

def last : List Tail → ℕ
  | [] => 0
  | e :: C => max e.c (last C)

def den (L : List Term) : ℕ := (L.map Term.b).prod

def slope (D : ℕ) (L : List Term) : ℕ :=
  (L.map fun e => e.w * (D*e.a/e.b)).sum

def good (D : ℕ) (L : List Term) : Bool :=
  L.all fun e => 0 < e.b && (D*e.a/e.b)*e.b == D*e.a

def val (e : Term) (N q : ℕ) := e.a*N/(e.b*q)

def samples (P : List Term) (x y z : ℕ) : List Term :=
  let S := x+y+z
  ⟨x,S,1⟩ :: ⟨y,S,1⟩ :: ⟨z,S,1⟩ :: P

def atPoint (P B : List Term) (C : List Tail) (x y z d u v : ℕ) : Bool :=
  let m := (x+y+z)*v
  decide (floors P u v ≤ floors B u v + costs C u v +
    (if x*u/m + y*u/m + z*u/m + 2 ≤ u/v then d else 0))

def checks (f : ℕ → ℕ → Bool) (R : ℕ) (e : Term) : Bool :=
  e.a == 0 || (List.range (e.a*R/e.b + 1)).all fun i => f (i*e.b) e.a

end Sweep
open Sweep

def test (P B : List Term) (C : List Tail) (x y z d : ℕ) : Bool :=
  let D := den (P ++ B)
  let f := atPoint P B C x y z d
  decide (0 < x+y+z) && decide (0 < D) && good D P && good D B &&
    decide (slope D P ≤ slope D B) && decide ((B.map Term.w).sum ≤ (C.map Tail.w).sum) &&
    f 0 1 && (samples P x y z).all (checks f (last C))

namespace Sweep

private theorem monotone_val {u v N q : ℕ} (hv : 0 < v) (hq : 0 < q)
    (h : u*q ≤ N*v) (e : Term) : val e u v ≤ val e N q := by
  unfold val
  by_cases hb : e.b = 0
  · simp [hb]
  have hp : 0 < e.b := Nat.pos_of_ne_zero hb
  refine (Nat.le_div_iff_mul_le (Nat.mul_pos hp hq)).mpr ?_
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    _ = (e.a*u/(e.b*v) * (e.b*v)) * q := by ac_rfl
    _ ≤ e.a*u*q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ e.a*N*v := by simpa only [mul_assoc] using Nat.mul_le_mul_left e.a h

private theorem monotone_floors {P : List Term} {u v N q : ℕ}
    (h : ∀ e ∈ P, val e u v ≤ val e N q) : floors P u v ≤ floors P N q := by
  induction P with
  | nil => exact le_rfl
  | cons e P ih =>
    simp only [floors, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h e (by simp)))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

private theorem monotone_costs {u v N q : ℕ} (hv : 0 < v) (h : u*q ≤ N*v)
    (C : List Tail) : costs C u v ≤ costs C N q := by
  induction C with
  | nil => exact le_rfl
  | cons e C ih =>
    simp only [costs, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    split
    next he =>
      have hc : e.c*q ≤ N := by
        apply Nat.le_of_mul_le_mul_right _ hv
        rw [mul_right_comm]
        exact (Nat.mul_le_mul_right _ he).trans h
      simp [hc]
    next => exact Nat.zero_le _

/-- Select the largest relevant jump up to the input rational number. -/
private theorem cover (L : List Term) {R N q : ℕ} (hq : 0 < q) (hN : N ≤ R*q)
    {f : ℕ → ℕ → Bool} (hf : f 0 1 = true)
    (h : L.all (checks f R) = true) :
    ∃ u v, 0 < v ∧ u*q ≤ N*v ∧ f u v = true ∧ ∀ e ∈ L, val e N q ≤ val e u v := by
  induction L with
  | nil => exact ⟨0, 1, by decide, by simp, hf, by simp⟩
  | cons e L ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨u, v, hv, hut, hfu, hlu⟩ := ih h.2
    by_cases hle : val e N q ≤ val e u v
    · exact ⟨u, v, hv, hut, hfu, by simpa only [List.forall_mem_cons] using And.intro hle hlu⟩
    have ha : 0 < e.a := by
      by_contra! hn
      simp [val, Nat.eq_zero_of_le_zero hn] at hle
    have hb : 0 < e.b := by
      by_contra! hn
      simp [val, Nat.eq_zero_of_le_zero hn] at hle
    let i := val e N q
    have hi : i < e.a*R/e.b + 1 := by
      have ht := monotone_val hq Nat.one_pos (show N*1 ≤ R*q by simpa using hN) e
      exact Nat.lt_succ_of_le (by simpa only [i, val, mul_one] using ht)
    have hj : i*e.b*q ≤ N*e.a := by
      rw [mul_assoc, mul_comm N]
      exact Nat.div_mul_le_self _ _
    have hfi := h.1
    simp only [checks, Bool.or_eq_true, beq_iff_eq, ha.ne', false_or,
      List.all_eq_true] at hfi
    have hval : i ≤ val e (i*e.b) e.a := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos hb ha)).mpr
      exact le_of_eq (by ac_rfl)
    have hcomp : u*e.a ≤ i*e.b*v := by
      by_contra! hn
      exact hle (hval.trans (monotone_val ha hv hn.le e))
    refine ⟨i*e.b, e.a, ha, hj, hfi i (List.mem_range.mpr hi), ?_⟩
    rw [List.forall_mem_cons]
    exact ⟨hval, fun a ha' => (hlu a ha').trans (monotone_val hv ha hcomp a)⟩

private theorem linear {L : List Term} {D N q : ℕ} (hq : 0 < q)
    (h : good D L = true) :
    D*q*floors L N q ≤ slope D L*N ∧
      slope D L*N ≤ D*q*(floors L N q + (L.map Term.w).sum) := by
  induction L with
  | nil => simp [floors, slope]
  | cons e L ih =>
    simp only [good, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hl, hu⟩ := ih h.2
    have hden := h.1.1
    have he : e.w*(D*e.a/e.b)*N*e.b = e.w*D*(e.a*N) := by
      calc
        _ = e.w*((D*e.a/e.b)*e.b)*N := by ac_rfl
        _ = _ := by rw [h.1.2]; ac_rfl
    have hlo : D*q*(e.w*val e N q) ≤ e.w*(D*e.a/e.b)*N := by
      apply Nat.le_of_mul_le_mul_right _ hden
      rw [he]
      calc
        _ = e.w*D*(e.a*N/(e.b*q)*(e.b*q)) := by unfold val; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have hup : e.w*(D*e.a/e.b)*N ≤ D*q*(e.w*val e N q + e.w) := by
      apply Nat.le_of_mul_le_mul_right _ hden
      rw [he]
      calc
        _ ≤ e.w*D*(e.b*q*(e.a*N/(e.b*q)+1)) :=
          Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (Nat.mul_pos hden hq)).le
        _ = _ := by unfold val; ring
    change D*q*(e.w*val e N q + floors L N q) ≤
        (e.w*(D*e.a/e.b) + slope D L)*N ∧
      (e.w*(D*e.a/e.b) + slope D L)*N ≤
        D*q*((e.w*val e N q + floors L N q) + (e.w + (L.map Term.w).sum))
    rw [mul_add, add_mul, add_add_add_comm (e.w * val e N q), mul_add (D*q)]
    exact ⟨Nat.add_le_add hlo hl, Nat.add_le_add hup hu⟩

private theorem final_cost {C : List Tail} {N q : ℕ} (h : last C*q ≤ N) :
    costs C N q = (C.map Tail.w).sum := by
  induction C with
  | nil => rfl
  | cons e C ih =>
    have hl := (Nat.mul_le_mul_right q (le_max_left e.c (last C))).trans h
    have hr := (Nat.mul_le_mul_right q (le_max_right e.c (last C))).trans h
    change (if e.c*q ≤ N then e.w else 0) + costs C N q = e.w + (C.map Tail.w).sum
    rw [ite_eq_left hl, ih hr]

private theorem atSmall {P B : List Term} {C : List Tail} {x y z d r q : ℕ}
    (hs : 0 < x+y+z) (hq : 0 < q) (hN : (x+y+z)*r ≤ last C*q)
    (hf : atPoint P B C x y z d 0 1 = true)
    (ht : (samples P x y z).all (checks (atPoint P B C x y z d) (last C)) = true) :
    floors P ((x+y+z)*r) q ≤ floors B ((x+y+z)*r) q + costs C ((x+y+z)*r) q +
      d * doubleCarry (x*r) (y*r) (z*r) q := by
  let S := x+y+z
  obtain ⟨u, v, hv, hle, hpt, hall⟩ := cover _ hq hN hf ht
  simp only [samples, List.forall_mem_cons] at hall
  obtain ⟨hx, hy, hz, hp⟩ := hall
  have dir (a : ℕ) : val ⟨a,S,1⟩ (S*r) q = a*r/q := by
    change a*(S*r)/(S*q) = a*r/q
    rw [mul_left_comm, Nat.mul_div_mul_left _ _ hs]
  rw [dir] at hx hy hz
  have htotal : u/v ≤ S*r/q := by
    simpa only [val, one_mul] using monotone_val hv hq hle (⟨1,1,1⟩ : Term)
  have hc : (if x*u/(S*v) + y*u/(S*v) + z*u/(S*v) + 2 ≤ u/v then d else 0) ≤
      d * doubleCarry (x*r) (y*r) (z*r) q := by
    split
    next h =>
      have hcarry : x*r/q + y*r/q + z*r/q + 2 ≤ (x*r + y*r + z*r)/q := by
        rw [← add_mul, ← add_mul]
        exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hx hy) hz) 2).trans
          (h.trans htotal)
      rw [doubleCarry, ite_eq_left hcarry, mul_one]
    next => exact Nat.zero_le _
  simp only [atPoint, decide_eq_true_eq] at hpt
  exact (monotone_floors hp).trans (hpt.trans <| Nat.add_le_add
    (Nat.add_le_add (monotone_floors fun e _ => monotone_val hv hq hle e)
      (monotone_costs hv hle C)) hc)

end Sweep

theorem sweep {P B : List Term} {C : List Tail} {x y z d r q : ℕ}
    (ht : test P B C x y z d = true) (hq : 1 < q) :
    floors P ((x+y+z)*r) q ≤ floors B ((x+y+z)*r) q + costs C ((x+y+z)*r) q +
      d * doubleCarry (x*r) (y*r) (z*r) q := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hd⟩, hp⟩, hb⟩, hsl⟩, hw⟩, hf⟩, h⟩ := ht
  have hpos : 0 < q := Nat.zero_lt_of_lt hq
  rcases le_total ((x+y+z)*r) (last C*q) with hN | hN
  · exact atSmall hs hpos hN hf h
  · rw [final_cost hN]
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hpos)
    exact (linear hpos hp).1.trans <| (Nat.mul_le_mul_right _ hsl).trans <|
      (linear hpos hb).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _))

end Erdos699.Seven.Analytic
