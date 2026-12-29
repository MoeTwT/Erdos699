module

public import Erdos699.EightNeighbor35RankARank
public import Erdos699.EightNeighborReal35First
import Mathlib.Tactic.Linarith

/-!
# A joint restriction at 3 and 5

Use 4374 = 2 · 3⁷ and 4375 = 7 · 5⁴. Their difference is one, so
the only additional denominator costs are those from 2 and 7.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk.Neighbors
open Nine FourPoint
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1000000000
set_option Elab.async false

theorem bound35 {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    17672440000000 ≤ price35 5592 7027 154 60302 (levels n).b (levels n).c := by
  exact price_lower35 (x:=2619) (y:=2973) (z:=4408) (k:=154) (H:=60302)
    (r:=5747) (A:=-1669964) (B:=97280) (C:=1767244)
    Neighbor35RankAFloor.uniform_rank Real35First.arch
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) hn hin

theorem price35_anti {I J k H u v u' v' : ℕ} (hk : 0 < k)
    (hu : u ≤ u') (hv : v ≤ v') :
    price35 I J k H u' v' ≤ price35 I J k H u v := by
  unfold price35
  have h₁ := Nat.mul_le_mul_left (H*1000) hu
  have h₂ := Nat.mul_le_mul_left (H*1000) hv
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Six2061.peak_mono (by omega) (Nat.sub_le_sub_left h₁ _)))
    (Six2061.peak_mono (by omega) (Nat.sub_le_sub_left h₂ _))) le_rfl

theorem corner35 {n b c : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w)
    (h : price35 5592 7027 154 60302 b c < 17672440000000) :
    (levels n).b < b ∨ (levels n).c < c := by
  by_contra! h'
  exact (not_lt_of_ge ((bound35 hn hin).trans (price35_anti (by decide) h'.1 h'.2))) h

theorem high_three {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).b < 698935 ∨ (levels n).c < 730000 :=
  corner35 hn hin (by decide +kernel)

theorem lower_three {n : ℕ} {w : Quad}
    (hn : 2^500000000 ≤ n) (hin : JointSlots.Input n w) :
    (levels n).b < 686898 ∨ (levels n).c < 750000 :=
  corner35 hn hin (by decide +kernel)

end Erdos699.Peaks.Eight.Hk.Neighbors
