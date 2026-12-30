module

public import Erdos699.EightNeighborShiftedScale
public import Erdos699.EightNeighbor57Fourth
public import Erdos699.EightHighPairRank
import all Erdos699.EightNeighborHighScale
import Mathlib.Tactic.NormNum

/-!
# Three additional consecutive-pole bounds

At the larger height the original entropy estimates suffice. The
prime-power correction is smaller and the denominator height is chosen
slightly below the height at which the real tangents were verified.
The resulting bounds apply to arbitrary lower corners.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors.Interior
open FourPoint Nine
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000000000

theorem rankA35 : PairRank 2619 2973 4408 0 154 12645 97401 :=
  pairRank_of_later_floor (F:=194) Neighbor35RankAFloor.entropy (by decide) Neighbor35RankAFloor.all_powers
    (by decide) (by decide) (by decide +kernel) (by decide)

open Real35First in
private theorem archA35 : ArchBound f35 2619 2973 4408 154 60297 12645 (-1671014) := by
  have hv : ShiftedScale.Estimate f35 {plan with start := 12645} 60297 7 2 :=
    ⟨HighScale.rescale valid (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  have hA : Budget {plan with start := 12645, fee := 2} (-1671014) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @ShiftedScale.arch_of_valid _ _ _ _ _ _ hv hA (by decide) (by decide) (by decide)

theorem boundA35 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    17684150000000 ≤ price35 5592 7027 154 60297 (levels n).b (levels n).c := by
  exact HighScale.large_price_lower35 (n:=n) (w:=w) (x:=2619) (y:=2973) (z:=4408) (k:=154)
    (H:=60297) (r:=12645) (A:=-1671014) (B:=97401) (C:=1768415) rankA35 archA35
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem rankB35 : PairRank 2629 2837 4534 0 160 12671 103986 :=
  pairRank_of_later_floor (F:=194) Neighbor35RankBFloor.entropy (by decide) Neighbor35RankBFloor.all_powers
    (by decide) (by decide) (by decide +kernel) (by decide)

open Real35Second in
private theorem archB35 : ArchBound f35 2629 2837 4534 160 60172 12671 (-1680638) := by
  have hv : ShiftedScale.Estimate f35 {plan with start := 12671} 60172 7 2 :=
    ⟨HighScale.rescale valid (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  have hA : Budget {plan with start := 12671, fee := 2} (-1680638) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @ShiftedScale.arch_of_valid _ _ _ _ _ _ hv hA (by decide) (by decide) (by decide)

theorem boundB35 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    17846240000000 ≤ price35 5466 7163 160 60172 (levels n).b (levels n).c := by
  exact HighScale.large_price_lower35 (n:=n) (w:=w) (x:=2629) (y:=2837) (z:=4534) (k:=160)
    (H:=60172) (r:=12671) (A:=-1680638) (B:=103986) (C:=1784624) rankB35 archB35
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem rankD57 : PairRank 2326 3227 4447 0 180 25999 88449 :=
  pairRank_of_later_floor (F:=135) Neighbor57RankDFloor.entropy (by decide) Neighbor57RankDFloor.all_powers
    (by decide) (by decide) (by decide +kernel) (by decide)

open Real57Fourth in
private theorem archD57 : ArchBound f57 2326 3227 4447 180 29326 25999 (-389876) := by
  have hv : ShiftedScale.Estimate f57 {plan with start := 25999} 29326 3327 14 :=
    ⟨HighScale.rescale valid (by decide) (by decide) (by decide),
      by decide, by decide, by decide, by decide, by decide⟩
  have hA : Budget {plan with start := 25999, fee := 14} (-389876) := by
    norm_num [Budget, LinePlan.μ, plan]
  exact @ShiftedScale.arch_of_valid _ _ _ _ _ _ hv hA (by decide) (by decide) (by decide)

theorem boundD57 {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    4783250000000 ≤ price57 5553 6773 180 29326 (levels n).d (levels n).c := by
  exact HighScale.large_price_lower57 (n:=n) (w:=w) (x:=2326) (y:=3227) (z:=4447) (k:=180)
    (H:=29326) (r:=25999) (A:=-389876) (B:=88449) (C:=478325) rankD57 archD57
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

def Allowed (b c d : ℕ) : Prop :=
  17684150000000 ≤ price35 5592 7027 154 60297 b c ∧
  17846240000000 ≤ price35 5466 7163 160 60172 b c ∧
  4783250000000 ≤ price57 5553 6773 180 29326 d c ∧
  18070380000000 ≤ price35 5466 7163 160 59782 b c ∧
  4983750000000 ≤ price57 5324 7021 288 28694 d c

instance (b c d : ℕ) : Decidable (Allowed b c d) := by
  unfold Allowed
  infer_instance

theorem allowed {n : ℕ} {w : Quad}
    (hn : 2^1100000000 ≤ n) (hin : JointSlots.Input n w) :
    Allowed (levels n).b (levels n).c (levels n).d :=
  ⟨boundA35 hn hin, boundB35 hn hin, boundD57 hn hin,
    ShiftedScale.high35 hn hin, ShiftedScale.high57 hn hin⟩

theorem lower {b c d b' c' d' : ℕ} (h : Allowed b c d)
    (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) : Allowed b' c' d' := by
  obtain ⟨ha,he,hv,hx,hy⟩ := h
  exact ⟨ha.trans (price35_anti (by decide) hb hc), he.trans (price35_anti (by decide) hb hc),
    hv.trans (price57_anti (by decide) hd hc), hx.trans (price35_anti (by decide) hb hc),
    hy.trans (price57_anti (by decide) hd hc)⟩

open Slots PeakBoundary in
theorem allowed5102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩) :
    Allowed (levels n).b (levels n).c (levels n).d := by
  choose pos ht hd using fun p => Slots.locate (by decide : 1 ≤ 8) n p
  have he : (Quad.pack pos).LE ⟨7,7,7,7⟩ :=
    ⟨Nat.le_of_lt_succ (ht 2), Nat.le_of_lt_succ (ht 3),
      Nat.le_of_lt_succ (ht 5), Nat.le_of_lt_succ (ht 7)⟩
  exact allowed (CyclicEight.high_height_large hij hj hbad (Or.inr (Or.inl hr)))
    (JointSlots.input hij hj hbad he (hd 2) (hd 3) (hd 5) (hd 7))

/-- Each triple represents its whole upper orthant in the b,c,d coordinates. -/
def corners : List (ℕ × ℕ × ℕ) := [
  (671700, 771249, 685038),
  (671700, 771251, 685037),
  (677993, 750506, 679298),
  (679217, 749262, 679298),
  (688725, 741386, 701285),
  (689278, 740197, 676726),
  (692705, 735125, 701285),
  (697052, 731219, 714428),
  (699176, 729859, 714428),
  (699326, 728248, 716728),
  (699326, 728250, 716727),
  (699378, 727427, 717509),
  (699378, 727428, 717508),
  (699572, 729060, 716024),
  (699572, 729636, 715560),
  (699601, 728564, 716447),
  (699601, 728871, 716182),
  (699766, 729530, 715643),
  (701001, 722952, 723283),
  (701001, 722962, 723282)]

private theorem checked : (corners.all fun t => decide (¬Allowed t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

theorem excludes {b c d : ℕ} (h : Allowed b c d) {x y z : ℕ}
    (hm : (x,y,z) ∈ corners) : b < x ∨ c < y ∨ d < z := by
  by_contra! he
  obtain ⟨hx,hy,hz⟩ := he
  have hall : ∀ t ∈ corners, decide (¬ Allowed t.1 t.2.1 t.2.2) = true :=
    List.all_eq_true.mp checked
  have hh := of_decide_eq_true (hall (x,y,z) hm)
  exact hh (lower h hx hy hz)

end Erdos699.Peaks.Eight.Hk.Neighbors.Interior
