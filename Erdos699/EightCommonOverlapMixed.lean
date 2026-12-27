module

public import Erdos699.EightCommonOverlap2061
public import Erdos699.EightCommonOverlap2071
import all Erdos699.EightCommonOverlap2061
import all Erdos699.EightResidualBounds

/-!
# A common partition for the two remaining orders

The lower bounds for the order 2071 imply both numerical hypotheses
of the partition for 2061. The coefficient comparison uses
25 times the degree-102 weight minus 29 times the degree-75 weight.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.CommonPeaks
open Slots Nine

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1000000000

private theorem compare_weights {x : Quad} (hl : Quad.LE ⟨409720,809105,303827,722621⟩ x)
    (hm : x.LE ⟨676110,999999,704635,999999⟩)
    (h75 : 222999643 ≤ Quad.dot ⟨80,102,26,93⟩ x) :
    258999562 ≤ Quad.dot ⟨90,129,39,99⟩ x := by
  simp only [Quad.LE, Quad.dot] at hl hm h75 ⊢
  omega

theorem mixed_profile {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩) :
    ((levels n).a < 533316 → SixOverlap.left (levels n)) ∧
      (533316 ≤ (levels n).a → SixOverlap.right (levels n)) := by
  rcases hr with hr|hr
  · exact SixOverlap.profile_of_order hij hj hbad hr
  obtain ⟨pos,ht,hd,hw⟩ := Residual.positions hij hj hbad hr
  have hl := (SevenOverlap.profile_of_order hij hj hbad hr).1
  obtain ⟨hn,h75⟩ := (lower_cases hij hj hbad).2 hr
  have h80 : 167999710 ≤ Quad.dot ⟨68,68,38,68⟩ (levels n) := by
    obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
    have h := numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 168000000 ≤ Quad.dot ⟨68,68,34,68⟩ (levels n) + 238 + 48 at h
    simp only [Quad.dot] at h ⊢
    clear * - h
    omega
  have hm : (levels n).LE ⟨676110,999999,704635,999999⟩ := by
    have ha : (levels n).a ≤ 676110 ∨ (levels n).b ≤ 747321 :=
      Grid.edge (p:=2) (q:=3) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    have hc : (levels n).b ≤ 758110 ∨ (levels n).c ≤ 704635 :=
      Grid.edge (p:=3) (q:=5) (large hij hj hbad) (by omega)
        (by decide) (by decide) (by decide +kernel)
    have hmax := levels_max (show 9 ≤ n by omega)
    simp only [Quad.LE] at hl hmax ⊢
    omega
  have hk : Quad.LE ⟨388473,763120,271845,672235⟩ (levels n) := by
    simp only [Quad.LE] at hl ⊢
    omega
  exact SixOverlap.split_bounds (combined_valid hn) hk hm h80 (compare_weights hl hm h75)
    (ReverseSeven.midpoint_split hn)

theorem overlap_mixed {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩ ∨ residues n 3 = ⟨2,0,7,1⟩)
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hr' : residues m 3 = ⟨2,0,6,1⟩ ∨ residues m 3 = ⟨2,0,7,1⟩)
    (hside : (levels n).a < 533316 ↔ (levels m).a < 533316) :
    2350000 ≤ min (levels n).a (levels m).a + min (levels n).b (levels m).b +
      min (levels n).c (levels m).c + min (levels n).d (levels m).d := by
  obtain ⟨hn₁,hn₂⟩ := mixed_profile hij hj hbad hr
  obtain ⟨hm₁,hm₂⟩ := mixed_profile hik hk hbad' hr'
  rcases lt_or_ge (levels n).a 533316 with hl|hl
  · exact SixOverlap.overlap_left (hn₁ hl) (hm₁ (hside.mp hl))
  · exact SixOverlap.overlap_right (hn₂ hl) (hm₂ (by omega))

end Erdos699.Peaks.Eight.CommonPeaks
