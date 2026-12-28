module

public import Erdos699.EightProfileBudget
import all Erdos699.EightAbsProfile
import all Erdos699.EightProductTree

/-!
# Propagating bounds in one staggered cell

The reconstructed coordinates give simultaneous lower bounds on pairs
and triples of levels. A step either uses a capped row to lower an upper
endpoint, or a subset sum to raise a lower endpoint. An empty box rules
out the cell. All endpoints and row numbers in a certificate are checked.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed.Refined
open Nine Nine.Combine ProfileCover ProductTree

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

abbrev Cell := ℕ × ℕ × ℕ

def floors (t : Cell) : List (Quad × ℕ) :=
  let c := reconstructed t
  [(⟨1,1,0,0⟩, c.a + c.b - 723504),
   (⟨1,0,1,0⟩, c.a + c.c - 723504),
   (⟨1,0,0,1⟩, c.a + c.d - 723504),
   (⟨0,1,1,0⟩, c.b + c.c - 723504),
   (⟨0,1,0,1⟩, c.b + c.d - 723504),
   (⟨0,0,1,1⟩, c.c + c.d - 723504),
   (⟨1,1,1,0⟩, c.a + c.b + c.c - 964672),
   (⟨1,1,0,1⟩, c.a + c.b + c.d - 964672),
   (⟨1,0,1,1⟩, c.a + c.c + c.d - 964672),
   (⟨0,1,1,1⟩, c.b + c.c + c.d - 964672),
   (⟨1,1,1,1⟩, 9882336)]

def obeys (F : List (Quad × ℕ)) (x : Quad) := ∀ v ∈ F, v.2 ≤ 4 * v.1.dot x

theorem cell_floors {x : Quad} (hx : pairedBounds x)
    (hbot : bottom.LE (reconstructed (pairedProfile x))) :
    obeys (floors (pairedProfile x)) x := by
  obtain ⟨hu,hv,hw,ha,hb,hc,hd⟩ := frame hx (profile_good hx)
  have hs := hx.1
  clear hx
  simp only [Quad.LE, bottom, reconstructed] at hbot
  obtain ⟨fa,fb,fc,fd⟩ := hbot
  simp only [Quad.sum] at hs hu hv hw ha hb hc hd
  simp only [obeys, floors, List.forall_mem_cons, List.not_mem_nil, false_implies,
    reconstructed, Quad.dot, zero_mul, one_mul, Nat.zero_add, Nat.add_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ => trivial⟩
  · clear * - hs hu fa fb
    omega
  · clear * - hs hv fa fc
    omega
  · clear * - hs hw fa fd
    omega
  · clear * - hs hw fb fc
    omega
  · clear * - hs hv fb fd
    omega
  · clear * - hs hu fc fd
    omega
  · clear * - hs hd fa fb fc
    omega
  · clear * - hs hc fa fb fd
    omega
  · clear * - hs hb fa fc fd
    omega
  · clear * - hs ha fb fc fd
    omega
  · clear * - hs
    omega

def getFloor (F : List (Quad × ℕ)) (i : ℕ) : Quad × ℕ :=
  F[i]?.getD (⟨0,0,0,0⟩,0)

private theorem floor_at {F : List (Quad × ℕ)} {x : Quad} (hf : obeys F x) (i : ℕ) :
    (getFloor F i).2 ≤ 4 * (getFloor F i).1.dot x := by
  unfold getFloor
  cases hi : F[i]? with
  | some v => exact hf v (List.mem_of_getElem? hi)
  | none => exact Nat.zero_le _

inductive Axis where
  | a | b | c | d

def put (x : Quad) (j : Axis) (m : ℕ) : Quad :=
  match j with
  | .a => ⟨m,x.b,x.c,x.d⟩
  | .b => ⟨x.a,m,x.c,x.d⟩
  | .c => ⟨x.a,x.b,m,x.d⟩
  | .d => ⟨x.a,x.b,x.c,m⟩

private theorem down {l x u : Quad} {j : Axis} {m : ℕ} (hl : l.LE x) (hu : x.LE u)
    (h : ¬ (put l j (m+1)).LE x) : x.LE (put u j m) := by
  cases j <;> simp only [put, Quad.LE] at * <;> omega

private theorem up {l x u : Quad} {j : Axis} {m : ℕ} (hl : l.LE x) (hu : x.LE u)
    (h : ¬ x.LE (put u j m)) : (put l j (m+1)).LE x := by
  cases j <;> simp only [put, Quad.LE] at * <;> omega

inductive Move where
  | lower (i : ℕ) (j : Axis) (m : ℕ)
  | upper (i : ℕ) (j : Axis) (m : ℕ)

def inspectBox (R : List Row) (F : List (Quad × ℕ)) : Quad → Quad → List Move → Bool
  | l, u, [] => decide (¬ l.LE u)
  | l, u, .lower i j m :: xs =>
      decide (4 * (getFloor F i).1.dot (put u j m) < (getFloor F i).2) &&
        inspectBox R F (put l j (m+1)) u xs
  | l, u, .upper i j m :: xs =>
      decide ((fetch R i).C ≤ (fetch R i).value (put l j (m+1))) &&
        inspectBox R F l (put u j m) xs

theorem inspectBox_sound {R : List Row} {F : List (Quad × ℕ)} {l x u : Quad} {xs : List Move}
    (hr : Valid R x) (hf : obeys F x) (hl : l.LE x) (hu : x.LE u)
    (ht : inspectBox R F l u xs = true) : False := by
  induction xs generalizing l u with
  | nil =>
    simp only [inspectBox, decide_eq_true_eq] at ht
    exact ht ⟨hl.1.trans hu.1, hl.2.1.trans hu.2.1, hl.2.2.1.trans hu.2.2.1,
      hl.2.2.2.trans hu.2.2.2⟩
  | cons e xs ih =>
    cases e with
    | lower i j m =>
      simp only [inspectBox, Bool.and_eq_true, decide_eq_true_eq] at ht
      apply ih (up hl hu ?_) hu ht.2
      intro he
      exact (not_lt_of_ge ((floor_at hf i).trans
        (Nat.mul_le_mul_left _ (Quad.dot_mono _ he)))) ht.1
    | upper i j m =>
      simp only [inspectBox, Bool.and_eq_true, decide_eq_true_eq] at ht
      apply ih hl (down hl hu ?_) ht.2
      intro he
      exact (not_lt_of_ge (ht.1.trans (ProductTree.mono _ he))) (valid_fetch hr i)

def checks (R : List Row) (p : Cell × List Move) : Bool :=
  inspectBox R (floors p.1) ((reconstructed p.1).map lower) ⟨999999,999999,999999,999999⟩ p.2

theorem checks_sound {R : List Row} {x : Quad} {p : Cell × List Move}
    (hr : Valid R x) (hx : pairedBounds x) (hu : x.LE ⟨999999,999999,999999,999999⟩)
    (hbot : bottom.LE (reconstructed (pairedProfile x)))
    (ht : checks R p = true) : pairedProfile x ≠ p.1 := by
  intro he
  have hc := coord hx
  have hl : ((reconstructed (pairedProfile x)).map lower).LE x := by
    clear * - hc
    simp only [Quad.LE, Quad.map, cap, lower] at hc ⊢
    exact ⟨by omega,by omega,by omega,by omega⟩
  unfold checks at ht
  rw [← he] at ht
  exact inspectBox_sound hr (cell_floors hx hbot) hl hu ht

end Erdos699.Peaks.Eight.ProfileSpeed.Refined
