module

public import Erdos699.NinePortfolioJoint
public import Erdos699.NineSharpRows
public import Erdos699.NineSharp
public import Erdos699.NineThreeRows
public import Erdos699.FourteenEdgeProof

/-!
# Ten further exclusions by the weighted decrease of a capped row

The fourteenth-column edges also bound the lower exponents for
column nine. A three-prime estimate applies independently of the
position tuple. The other rows are filtered by their shift equations.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Portfolio
open Slots Fourteen

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def extraPositions : List Quad := [
  ⟨0,2,1,5⟩, ⟨0,2,4,1⟩, ⟨0,2,5,1⟩, ⟨1,2,0,4⟩, ⟨1,2,4,0⟩, ⟨1,4,2,0⟩,
  ⟨2,0,6,1⟩, ⟨4,2,0,1⟩, ⟨5,0,1,2⟩, ⟨5,2,1,0⟩]

private def sharpBank : List Joint := [
  Nine.Rows.p2, Nine.Rows.p4, Nine.Rows.p6, Nine.Rows.p10,
  Nine.Rows.s1, Nine.Rows.s2, Nine.Rows.s3, Nine.Rows.s4,
  Nine.Rows.s5, Nine.Rows.s6, Nine.Rows.s7, Nine.Rows.s8,
  Nine.Rows.s9]

private theorem sharpBank_valid : ∀ r ∈ sharpBank, r.numeric 1000000 100000000 ∧ r.seed.common :=
  List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p2_numeric, Nine.Rows.p2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p4_numeric, Nine.Rows.p4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p6_numeric, Nine.Rows.p6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.p10_numeric, Nine.Rows.p10_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s1_numeric, Nine.Rows.s1_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s2_numeric, Nine.Rows.s2_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s3_numeric, Nine.Rows.s3_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s4_numeric, Nine.Rows.s4_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s5_numeric, Nine.Rows.s5_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s6_numeric, Nine.Rows.s6_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s7_numeric, Nine.Rows.s7_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s8_numeric, Nine.Rows.s8_common⟩,
    List.forall_mem_cons.mpr ⟨⟨Nine.Rows.s9_numeric, Nine.Rows.s9_common⟩,
    by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def triple : Combine.Row :=
  ⟨⟨1,1,0,1⟩, ⟨613392,874984,0,904055⟩, 2359600⟩

private theorem triple_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    triple.holds (levels n) := by
  have h := Three.cut1_holds hn hn9
  clear hn
  change min (low 9 1000000 n 3) 874984 + min (low 9 1000000 n 7) 904055 +
    min (low 9 1000000 n 2) 613392 < 2359600 at h
  simp only [triple, Combine.Row.holds, Combine.Row.value, levels, Quad.pack, one_mul, zero_mul,
    min_self, Nat.add_zero]
  omega

private def tests (P : Quad) : List Combine.Row := triple :: Combine.rowsAt P sharpBank

private def edgeSet := Envelope.baseEdges ++ Fourteen.edges

private theorem smaller {a b n : ℕ} (h : a ≤ b) (hn : 2^b ≤ n) : 2^a ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hn

private theorem edgeSet_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Holds n edgeSet := by
  have hn' : 2^50000000 ≤ n :=
    smaller (a:=50000000) (b:=100000000) (by decide) hn
  exact holds_append (Envelope.verified hn hn14) (Fourteen.edges_hold hn' hn14)

private def target (m : Quad) : ℕ := 181*1000000 - (m.sum + 5187/100)

private def accepts (A P : Quad) : Bool :=
  let m := P.map P54.m
  decide (m.dot A < target m) || (tests P).any (Combine.Row.sharp A m (target m))

private theorem accepts_sound {x A P : Quad} (hx : x.LE A)
    (hs : Combine.RowsHold x (tests P)) (h : accepts A P = true) :
    (P.map P54.m).dot x < target (P.map P54.m) := by
  simp only [accepts, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨r,hr,h⟩
  · exact lt_of_le_of_lt (Quad.dot_mono _ hx) h
  · exact Combine.Row.sharp_sound hx (hs _ hr) h

private def sharpTreeBranch31 : Tree :=
  (.split 209 (.split 3 (.split 66 (.split 1 (.split 6 .leaf .leaf) .leaf) (.split 15 .leaf .leaf))
    (.split 11 (.split 170 (.split 23 .leaf (.split 177 .leaf .leaf)) .leaf)
    (.split 5 (.split 23 .leaf .leaf) (.split 23 .leaf .leaf))))
    (.split 214 (.split 66 (.split 1 (.split 6 .leaf (.split 68 .leaf .leaf))
    (.split 13 (.split 22 .leaf .leaf) .leaf))
    (.split 15 .leaf (.split 14 .leaf .leaf)))
    (.split 17 (.split 1 (.split 6 .leaf (.split 2 .leaf .leaf))
    (.split 7 (.split 2 (.split 22 .leaf (.split 68 .leaf .leaf)) .leaf)
    (.split 22 .leaf .leaf)))
    (.split 18 (.split 7 (.split 2 (.split 68 .leaf .leaf) .leaf) (.split 68 .leaf .leaf))
    (.split 20 .leaf .leaf)))))

private def sharpTreeBranch35 : Tree :=
  (.split 23 .leaf (.split 26 .leaf .leaf))

private def sharpTreeBranch62 : Tree :=
  (.split 136 (.split 3 (.split 66 (.split 118 (.split 6 .leaf .leaf) .leaf) (.split 15 .leaf .leaf))
    (.split 216 (.split 170 sharpTreeBranch35 (.split 25 .leaf .leaf))
    (.split 5 sharpTreeBranch35 (.split 23 .leaf .leaf))))
    (.split 146 (.split 216 (.split 177 (.split 170 .leaf .leaf) (.split 26 .leaf .leaf))
    (.split 26 (.split 5 .leaf .leaf)
    (.split 174 (.split 5 .leaf .leaf) (.split 32 .leaf .leaf))))
    (.split 130 (.split 28 (.split 49 (.split 32 .leaf .leaf) (.split 32 .leaf (.split 61 .leaf .leaf)))
    (.split 33 (.split 32 .leaf .leaf)
    (.split 43 (.split 133 .leaf .leaf) (.split 27 .leaf .leaf))))
    (.split 30 (.split 33 .leaf (.split 31 .leaf .leaf)) (.split 33 .leaf .leaf)))))

private def sharpTree : Tree :=
  (.split 9 sharpTreeBranch31 sharpTreeBranch62)

private def coverWalk (E : List Edge) : (ℕ → ℕ) → Tree → Bool
  | U, .leaf => extraPositions.all (accepts (Quad.pack U))
  | U, .split i l r =>
    match E[i]? with
    | none => false
    | some (p,q,u,v) => coverWalk E (tighten U p u) l && coverWalk E (tighten U q v) r

private theorem coverWalk_sound {n : ℕ} {U : ℕ → ℕ} {E : List Edge} {c : Tree} {q : Quad}
    (hq : q ∈ extraPositions) (hs : Combine.RowsHold (levels n) (tests q))
    (hE : Holds n E) (hU : ∀ p, Fourteen.level 1000000 n p ≤ U p)
    (h : coverWalk E U c = true) :
    (q.map P54.m).dot (levels n) < target (q.map P54.m) := by
  induction c generalizing U with
  | leaf =>
    simp only [coverWalk, List.all_eq_true] at h
    have hu : (levels n).LE (Quad.pack U) :=
      ⟨(Envelope.compare (p:=2) (by decide)).trans (hU 2),
       (Envelope.compare (p:=3) (by decide)).trans (hU 3),
       (Envelope.compare (p:=5) (by decide)).trans (hU 5),
       (Envelope.compare (p:=7) (by decide)).trans (hU 7)⟩
    exact accepts_sound hu hs (h _ hq)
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
    | none => simp [coverWalk, he] at h
    | some e =>
      rcases e with ⟨p,q,u,v⟩
      simp only [coverWalk, he, Bool.and_eq_true] at h
      rcases hE _ (List.mem_of_getElem? he) with hu | hv
      · exact ihl (shrink hu) h.1
      · exact ihr (shrink hv) h.2

private theorem cover_computed :
    coverWalk edgeSet (fun _ => 1000000) sharpTree = true := by
  decide +kernel

theorem not_extraPositions {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hn : 2^100000000 ≤ n) : Quad.pack pos ∉ extraPositions := by
  have hn14 : 14 ≤ n := by clear hn; omega
  have hn9 : 9 ≤ n := le_trans (by decide) hn14
  intro hq
  have hs : Combine.RowsHold (levels n) (tests (Quad.pack pos)) :=
    Combine.RowsHold.cons (triple_holds hn hn9)
      (Combine.rowsAt_sound (P:=Quad.pack pos) hn hn9 ht hd rfl sharpBank_valid)
  have hu := coverWalk_sound hq hs (edgeSet_holds hn hn14)
    (Fourteen.level_max hn14 1000000) cover_computed
  have hl := weight_lower (pos:=pos) (m:=P54.m) hn hn9 (P54.bound hij hj ht hd hbad)
  change 181*1000000 ≤ ((Quad.pack pos).map P54.m).dot (levels n) +
    ((Quad.pack pos).map P54.m).sum + 5187/100 at hl
  clear hn
  unfold target at hu
  omega

/-- Ordered positions still requiring an exclusion argument. -/
def remaining44 : List Quad := [
  ⟨0,1,0,2⟩, ⟨0,1,2,3⟩, ⟨0,1,3,2⟩, ⟨0,1,4,2⟩, ⟨0,1,5,2⟩, ⟨0,2,0,1⟩,
  ⟨0,2,1,3⟩, ⟨0,2,1,4⟩, ⟨0,2,3,1⟩, ⟨0,3,1,2⟩, ⟨0,3,2,1⟩, ⟨0,4,1,2⟩,
  ⟨0,4,2,1⟩, ⟨1,0,1,2⟩, ⟨1,0,2,3⟩, ⟨1,0,2,4⟩, ⟨1,0,3,2⟩, ⟨1,2,0,3⟩,
  ⟨1,2,1,0⟩, ⟨1,2,3,0⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩, ⟨1,4,0,2⟩, ⟨2,0,1,3⟩,
  ⟨2,0,2,1⟩, ⟨2,0,3,1⟩, ⟨2,0,4,1⟩, ⟨2,0,5,1⟩, ⟨2,1,0,3⟩, ⟨2,1,2,0⟩,
  ⟨2,1,3,0⟩, ⟨2,1,4,0⟩, ⟨2,3,0,1⟩, ⟨2,3,1,0⟩, ⟨3,0,1,2⟩, ⟨3,0,2,1⟩,
  ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩, ⟨4,0,1,2⟩, ⟨4,0,2,1⟩,
  ⟨4,1,2,0⟩, ⟨5,0,2,1⟩]

theorem remaining44_length : remaining44.length = 44 := by decide +kernel

theorem remaining44_nodup : remaining44.Nodup := by decide +kernel

/-- All peaks lie in slots 0 through 5. The peaks at 3 and 7 lie in slots 0 through 4. -/
theorem remaining44_bounds {q : Quad} (hq : q ∈ remaining44) :
    q.a < 6 ∧ q.b < 5 ∧ q.c < 6 ∧ q.d < 5 ∧
      q.a ≠ q.b ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d := by
  have h : ∀ p ∈ remaining44, p.a < 6 ∧ p.b < 5 ∧ p.c < 6 ∧ p.d < 5 ∧
      p.a ≠ p.b ∧ p.a ≠ p.d ∧ p.b ≠ p.c ∧ p.b ≠ p.d ∧ p.c ≠ p.d := by decide +kernel
  exact h q hq

theorem mem_remaining44 {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2) {pos : ℕ → ℕ}
    (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 9 ≤ q ∧ q ∣ Nat.gcd (n.choose 9) (n.choose j))
    (hr : NineRestrictions n) : Quad.pack pos ∈ remaining44 := by
  have cover : ∀ p ∈ remaining54, p ∈ extraPositions ∨ p ∈ remaining44 := by decide +kernel
  exact (cover _ (mem_remaining54 hij hj ht hd hbad hr)).resolve_left
    (not_extraPositions hij hj ht hd hbad hr.1)

end Erdos699.Peaks.Nine.Portfolio
