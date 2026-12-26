module

public import Erdos699.NineRemaining
public import Erdos699.NinePortfolioRows
public import Erdos699.NineCombineJoint

/-!
# Joint bounds for 23 more position vectors in column nine

Every leaf first tries the degree-54 inequality at the upper corner.
When this fails, one applicable joint row can force enough decrease
in the weighted sum. Both the applicability and the numerical gain
are checked from the position vector and the upper corner.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def additional : List Quad := [
  ⟨0,1,2,4⟩, ⟨0,1,2,5⟩, ⟨0,1,6,2⟩, ⟨0,2,6,1⟩, ⟨0,5,1,2⟩, ⟨0,5,2,1⟩,
  ⟨1,0,4,2⟩, ⟨1,0,5,2⟩, ⟨1,0,6,2⟩, ⟨1,0,7,2⟩, ⟨1,2,5,0⟩, ⟨1,2,6,0⟩,
  ⟨2,0,1,4⟩, ⟨2,0,7,1⟩, ⟨2,1,0,4⟩, ⟨2,1,5,0⟩, ⟨2,1,6,0⟩, ⟨2,1,7,0⟩,
  ⟨2,4,0,1⟩, ⟨2,4,1,0⟩, ⟨4,1,0,2⟩, ⟨4,2,1,0⟩, ⟨5,1,2,0⟩]

private def bank : List Joint := [
  Nine.Rows.p1, Nine.Rows.p2, Nine.Rows.p3, Nine.Rows.p4,
  Nine.Rows.p5, Nine.Rows.p6, Nine.Rows.p7, Nine.Rows.p8,
  Nine.Rows.p9, Nine.Rows.p10, Nine.Rows.p11, Nine.Rows.p12]

private theorem bank_valid : ∀ r ∈ bank, r.numeric 1000000 100000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p1_numeric, Nine.Rows.p1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p2_numeric, Nine.Rows.p2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p3_numeric, Nine.Rows.p3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p4_numeric, Nine.Rows.p4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p5_numeric, Nine.Rows.p5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p7_numeric, Nine.Rows.p7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p8_numeric, Nine.Rows.p8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p9_numeric, Nine.Rows.p9_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p11_numeric, Nine.Rows.p11_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p12_numeric, Nine.Rows.p12_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def limit (m w : ℕ) : ℕ := if w = 0 then 1000 else 2*m/w

private def factor (m w : Quad) : ℕ :=
  min (min (limit m.a w.a) (limit m.b w.b)) (min (limit m.c w.c) (limit m.d w.d))

private def threshold (m : Quad) : ℕ := 181*1000000 - (m.sum + 5187/100)

private def passed (A P : Quad) : Bool :=
  let m := P.map P54.m
  decide (m.dot A < threshold m) ||
    (Combine.rowsAt P bank).any fun r =>
      Combine.check A m (threshold m) 2 [(factor m r.w, r)]

private theorem passed_sound {x A P : Quad} (hx : x.LE A)
    (hs : Combine.RowsHold x (Combine.rowsAt P bank)) (h : passed A P = true) :
    (P.map P54.m).dot x < threshold (P.map P54.m) := by
  simp only [passed, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨r,hr,h⟩
  · exact lt_of_le_of_lt (Quad.dot_mono _ hx) h
  · refine Combine.check_sound (ts:=[(factor (P.map P54.m) r.w,r)]) (d:=2) hx ?_ h
    exact List.forall_mem_cons.mpr ⟨hs _ hr, by simp⟩

private def jointTreeBranch28 : Tree :=
  (.split 10 (.split 3 (.split 0 (.split 1 (.split 6 .leaf .leaf) .leaf) .leaf)
    (.split 11 (.split 4 (.split 23 .leaf .leaf) (.split 25 .leaf .leaf))
    (.split 5 (.split 23 .leaf .leaf) (.split 23 .leaf .leaf))))
    (.split 12 (.split 0 (.split 1 (.split 6 .leaf .leaf) (.split 13 .leaf .leaf))
    (.split 14 (.split 15 .leaf .leaf) (.split 16 .leaf .leaf)))
    (.split 17 (.split 1 (.split 6 .leaf (.split 2 .leaf .leaf))
    (.split 7 (.split 2 .leaf (.split 22 .leaf .leaf)) .leaf))
    (.split 18 (.split 7 (.split 2 .leaf (.split 19 .leaf (.split 22 .leaf .leaf))) .leaf)
    (.split 20 (.split 22 .leaf .leaf) .leaf)))))

private def jointTreeBranch32 : Tree :=
  (.split 23 .leaf (.split 26 .leaf .leaf))

private def jointTree : Tree :=
  (.split 9 jointTreeBranch28
    (.split 21 (.split 3 (.split 0 (.split 22 (.split 6 .leaf .leaf) .leaf) .leaf)
    (.split 8 (.split 4 jointTreeBranch32 (.split 25 .leaf .leaf))
    (.split 5 jointTreeBranch32 (.split 23 .leaf .leaf))))
    (.split 24 (.split 8 (.split 25 (.split 4 .leaf .leaf) (.split 26 .leaf .leaf))
    (.split 26 (.split 5 .leaf .leaf) (.split 5 .leaf .leaf)))
    (.split 27 (.split 28 (.split 29 .leaf .leaf) .leaf)
    (.split 30 (.split 31 .leaf .leaf) .leaf)))))

private def jointWalk (E : List Edge) : (ℕ → ℕ) → Tree → Bool
  | U, .leaf => additional.all (passed (Quad.pack U))
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => jointWalk E (tighten U p u) l && jointWalk E (tighten U q v) r

private theorem jointWalk_sound {n : ℕ} {U : ℕ → ℕ} {E : List Edge} {c : Tree} {q : Quad}
    (hq : q ∈ additional) (hs : Combine.RowsHold (levels n) (Combine.rowsAt q bank))
    (hE : Holds n E) (hU : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (h : jointWalk E U c = true) :
    (q.map P54.m).dot (levels n) < threshold (q.map P54.m) := by
  induction c generalizing U with
  | leaf =>
    simp only [jointWalk, List.all_eq_true] at h
    have hu : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (p:=2) (by decide)).trans (hU 2),
       (Envelope.compare (p:=3) (by decide)).trans (hU 3),
       (Envelope.compare (p:=5) (by decide)).trans (hU 5),
       (Envelope.compare (p:=7) (by decide)).trans (hU 7)⟩
    exact passed_sound hu hs (h _ hq)
  | split i l r ihl ihr =>
    have shrink {p u : ℕ} (hu : Fourteen.level 1000000 n p ≤ u)
        (q : ℕ) : Fourteen.level 1000000 n q ≤ tighten U p u q := by
      unfold tighten
      split
      · rename_i he
        subst q
        exact le_min (hU p) hu
      · exact hU q
    cases he : E[i]? with
    | none => simp [jointWalk, he] at h
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [jointWalk, he, Bool.and_eq_true] at h
      rcases hE _ (List.mem_of_getElem? he) with hu | hv
      · exact ihl (shrink hu) h.1
      · exact ihr (shrink hv) h.2

private theorem joint_computed :
    jointWalk Envelope.baseEdges (fun _ => 1000000) jointTree = true := by
  decide +kernel

theorem not_additional {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hn : 2^100000000 ≤ n) : Quad.pack pos ∉ additional := by
  have hn14 : 14 ≤ n := by clear hn; omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  intro hq
  have hs := Combine.rowsAt_sound (P:=Quad.pack pos) hn hn9 ht hd rfl bank_valid
  have hu := jointWalk_sound hq hs (Envelope.verified hn hn14)
    (Fourteen.level_max hn14 1000000) joint_computed
  have hl := weight_lower (pos:=pos) (m:=P54.m) hn hn9 (P54.bound hij hj ht hd hbad)
  change 181*1000000 ≤ ((Quad.pack pos).map P54.m).dot (levels n) +
    ((Quad.pack pos).map P54.m).sum + 5187/100 at hl
  clear hn
  unfold threshold at hu
  omega

/-- Ordered positions still requiring an exclusion argument. -/
def remaining54 : List Quad := [
  ⟨0,1,0,2⟩, ⟨0,1,2,3⟩, ⟨0,1,3,2⟩, ⟨0,1,4,2⟩, ⟨0,1,5,2⟩, ⟨0,2,0,1⟩,
  ⟨0,2,1,3⟩, ⟨0,2,1,4⟩, ⟨0,2,1,5⟩, ⟨0,2,3,1⟩, ⟨0,2,4,1⟩, ⟨0,2,5,1⟩,
  ⟨0,3,1,2⟩, ⟨0,3,2,1⟩, ⟨0,4,1,2⟩, ⟨0,4,2,1⟩, ⟨1,0,1,2⟩, ⟨1,0,2,3⟩,
  ⟨1,0,2,4⟩, ⟨1,0,3,2⟩, ⟨1,2,0,3⟩, ⟨1,2,0,4⟩, ⟨1,2,1,0⟩, ⟨1,2,3,0⟩,
  ⟨1,2,4,0⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩, ⟨1,4,0,2⟩, ⟨1,4,2,0⟩, ⟨2,0,1,3⟩,
  ⟨2,0,2,1⟩, ⟨2,0,3,1⟩, ⟨2,0,4,1⟩, ⟨2,0,5,1⟩, ⟨2,0,6,1⟩, ⟨2,1,0,3⟩,
  ⟨2,1,2,0⟩, ⟨2,1,3,0⟩, ⟨2,1,4,0⟩, ⟨2,3,0,1⟩, ⟨2,3,1,0⟩, ⟨3,0,1,2⟩,
  ⟨3,0,2,1⟩, ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩, ⟨4,0,1,2⟩,
  ⟨4,0,2,1⟩, ⟨4,1,2,0⟩, ⟨4,2,0,1⟩, ⟨5,0,1,2⟩, ⟨5,0,2,1⟩, ⟨5,2,1,0⟩]

theorem remaining54_length : remaining54.length = 54 := by decide +kernel

theorem remaining54_nodup : remaining54.Nodup := by decide +kernel

theorem mem_remaining54 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining54 := by
  have cover : ∀ p ∈ remaining, p ∈ additional ∨ p ∈ remaining54 := by decide +kernel
  exact (cover _ (mem_remaining hij hj ht hd hbad hr)).resolve_left
    (not_additional hij hj ht hd hbad hr.1)

end Erdos699.Peaks.Nine.Portfolio
