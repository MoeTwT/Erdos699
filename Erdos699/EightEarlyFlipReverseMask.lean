module

public import Erdos699.SevenFloorBridge
public import Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorPackedSound
import all Erdos699.SevenFloorFast3
import all Erdos699.SevenFloorFast4
import all Erdos699.SevenFloorFast6
import all Erdos699.SevenFloorSweep

/-!
# Floor estimates with two half-integer parameters

The jump of a floor reverse by one half is the difference between
the floors at twice the argument and at the argument itself.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse.Mask
open Erdos699.Seven.Analytic
open Sweep Series Fast
set_option Elab.async false
set_option maxHeartbeats 2000000

def phases (x y z : ℕ) : List Term :=
  let S := 2*(x+y+z)
  [⟨x,S,1⟩,⟨y,S,1⟩,⟨x+y-z,S,1⟩,⟨z,S,1⟩]

def other (x y z : ℕ) : List Term :=
  let S := 2*(x+y+z)
  [⟨2*(x+y-z),S,1⟩,⟨2*z,S,1⟩]

def hit (x y z N q : ℕ) : ℕ :=
  if floors (phases x y z) N q + 2 ≤ floors (other x y z) N q then 1 else 0

def point (P B : List Term) (C : List Tail) (x y z d u v : ℕ) : Bool :=
  decide (floors P u v ≤ floors B u v + costs C u v +
    (if floors (phases x y z) u v + 2 ≤ floors (other x y z) u v then d else 0))

def verified (P B : List Term) (C : List Tail) (x y z d : ℕ) : Bool :=
  let D := den (P ++ B)
  let f := point P B C x y z d
  decide (0 < D) && good D P && good D B &&
    decide (slope D P ≤ slope D B) && decide ((B.map Term.w).sum ≤ (C.map Tail.w).sum) &&
    f 0 1 && (phases x y z ++ P).all (checks f (last C))

private theorem sweepAt {P B : List Term} {C : List Tail} {x y z d N q : ℕ}
    (hN : N ≤ last C*q) (hq : 0 < q)
    (hf : point P B C x y z d 0 1 = true)
    (ht : (phases x y z ++ P).all (checks (point P B C x y z d) (last C)) = true) :
    floors P N q ≤ floors B N q + costs C N q + d * hit x y z N q := by
  obtain ⟨u,v,hv,hle,hpt,hall⟩ := cover _ hq hN hf ht
  have hp : floors P N q ≤ floors P u v := monotone_floors fun e he =>
    hall e (List.mem_append_right _ he)
  have ha : floors (phases x y z) N q ≤ floors (phases x y z) u v :=
    monotone_floors fun e he => hall e (List.mem_append_left _ he)
  have hb : floors (other x y z) u v ≤ floors (other x y z) N q :=
    monotone_floors fun e _ => monotone_val hv hq hle e
  have hc : (if floors (phases x y z) u v + 2 ≤ floors (other x y z) u v then d else 0) ≤
      d * hit x y z N q := by
    unfold hit
    split
    next h =>
      rw [ite_eq_left (((Nat.add_le_add_right ha 2).trans h).trans hb),mul_one]
    · exact Nat.zero_le _
  simp only [point,decide_eq_true_eq] at hpt
  exact hp.trans (hpt.trans <| Nat.add_le_add
    (Nat.add_le_add (monotone_floors fun e _ => monotone_val hv hq hle e)
      (monotone_costs hv hle C)) hc)

theorem full {P B : List Term} {E F : List Tail} {x y z d t b h N q : ℕ}
    (ht : verified P B (⟨t,b⟩ :: E) x y z d = true)
    (hi : Bands.Band P B (E ++ F) 0 t h)
    (h₁ : last (E ++ F) ≤ h) (h₂ : (B.map Term.w).sum ≤ ((E ++ F).map Tail.w).sum)
    (hq : 1 < q) :
    floors P N q ≤ floors B N q + costs (E ++ F) N q + d * hit x y z N q := by
  have hpos : 0 < q := Nat.zero_lt_of_lt hq
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨hd,hp⟩,hb⟩,hsl⟩,_⟩,hf⟩,hall⟩ := ht
  rcases lt_or_ge N (t*q) with hs | hs
  · have hc : costs (⟨t,b⟩ :: E) N q ≤ costs (E ++ F) N q := by
      simp only [costs, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ite_eq_right (not_le_of_gt hs), Nat.zero_add]
      exact Nat.le_add_right _ _
    exact (sweepAt (C:=⟨t,b⟩::E) (hs.le.trans (Nat.mul_le_mul_right q (le_max_left t (last E)))) hpos hf hall).trans (Nat.add_le_add_right (Nat.add_le_add_left hc _) _)
  apply le_trans _ (Nat.le_add_right _ _)
  rcases lt_or_ge N (h*q) with he | he
  · exact (Nat.le_add_right _ 0).trans (hi hpos hs he)
  · rw [final_cost ((Nat.mul_le_mul_right _ h₁).trans he)]
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd hpos)
    exact (linear hpos hp).1.trans <| (Nat.mul_le_mul_right _ hsl).trans <|
      (linear hpos hb).2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h₂ _))

def prep (P B : List Term) (C : List Tail) (x y z d : ℕ)
    (dirs : List (ℕ × ℕ)) : Bool :=
  let D := den (P ++ B)
  decide (0 < D) && good D P && good D B &&
    decide (slope D P ≤ slope D B) && decide ((B.map Term.w).sum ≤ (C.map Tail.w).sum) &&
    point P B C x y z d 0 1 && (phases x y z ++ P).all (Packed.covers dirs)

def Covered (P B : List Term) (C : List Tail) (x y z d u v s t : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ ∀ i, s ≤ i → i < t → point P B C x y z d (i*u) v = true

theorem join {P B : List Term} {C : List Tail} {x y z d u v s m t : ℕ}
    (h1 : Covered P B C x y z d u v s m) (h2 : Covered P B C x y z d u v m t) :
    Covered P B C x y z d u v s t := by
  refine ⟨h1.1, h1.2.1, fun i hi hj => ?_⟩
  rcases lt_or_ge i m with h | h
  · exact h1.2.2 i hi h
  · exact h2.2.2 i h hj

private theorem cross_point {P B : List Term} {C : List Tail} {x y z d a b m n : ℕ}
    (hb : 0 < b) (hn : 0 < n) (h : a*n = m*b) :
    point P B C x y z d a b = point P B C x y z d m n := by
  have hf (L : List Term) : floors L a b = floors L m n := by
    simp only [floors, Packed.cross_val hb hn h]
  have hc : costs C a b = costs C m n := by
    have ht (c : ℕ) : c*b ≤ a ↔ c*n ≤ m := by
      rw [← Nat.mul_le_mul_right_iff hn, h, mul_right_comm, Nat.mul_le_mul_right_iff hb]
    simp only [costs, ht]
  simp only [point, hf, hc]

def Complete (P B : List Term) (C : List Tail) (x y z d : ℕ) (dirs : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ dirs, Covered P B C x y z d p.1 p.2 0 (last C*p.2/p.1+1)

theorem nil {P B : List Term} {C : List Tail} {x y z d : ℕ} :
    Complete P B C x y z d [] := by simp [Complete]

theorem cons {P B : List Term} {C : List Tail} {x y z d u v : ℕ} {dirs : List (ℕ × ℕ)}
    (h : Covered P B C x y z d u v 0 (last C*v/u+1)) (ht : Complete P B C x y z d dirs) :
    Complete P B C x y z d ((u,v)::dirs) := by
  rw [Complete, List.forall_mem_cons]
  exact ⟨h, ht⟩

theorem of_windows {P B : List Term} {C : List Tail} {x y z d : ℕ} {dirs : List (ℕ × ℕ)}
    (ht : prep P B C x y z d dirs = true) (hdirs : Complete P B C x y z d dirs) :
    verified P B C x y z d = true := by
  simp only [prep, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨h, hcov⟩ := ht
  simp only [verified, Bool.and_eq_true, List.all_eq_true]
  refine ⟨h, fun e he => ?_⟩
  have h := hcov e he
  simp only [Packed.covers, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at h
  simp only [checks, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
  by_cases ha : e.a = 0
  · exact Or.inl ha
  right
  obtain ⟨⟨u,v⟩, hp, k, hk⟩ := h.resolve_left ha
  change e.b*v = e.a*u*k at hk
  obtain ⟨hu, hv, hf⟩ := hdirs (u,v) hp
  intro i hi
  have hmul : i*e.b ≤ e.a*last C :=
    (Nat.mul_le_mul_right e.b (Nat.le_of_lt_succ (List.mem_range.mp hi))).trans
      (Nat.div_mul_le_self _ _)
  have hc : i*e.b*v = i*k*u*e.a := by rw [mul_assoc, hk]; ac_rfl
  rw [cross_point (Nat.pos_of_ne_zero ha) hv hc]
  apply hf _ (Nat.zero_le _)
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le hu).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero ha)
  rw [← hc]
  change i*e.b*v ≤ last C*v*e.a
  exact (Nat.mul_le_mul_right v hmul).trans_eq (by ac_rfl)


end Erdos699.Peaks.Eight.AP.Interval.Reverse.Mask
