module

public import Erdos699.EightShortLink
public import Erdos699.EightShortCrossData
public import Erdos699.EightShortCrossGrowth

/-!
# A single row across both placements

The positions for 2 and 5 still agree when the placements differ.
The other two ordered pairs of residues are (2,6) and (6,2).
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.ShortSpan
open Slots Nine Abs Polynomial

set_option maxHeartbeats 4500000
set_option exponentiation.threshold 1000000000

def crossed (w v : Quad) : Prop :=
  (w = ⟨0,6,1,2⟩ ∧ v = ⟨0,2,1,6⟩) ∨ (w = ⟨0,2,1,6⟩ ∧ v = ⟨0,6,1,2⟩)

private theorem cross_positions {n m p : ℕ} (hc : crossed (residues n 3) (residues m 3))
    (hp : p ∈ indices 8) :
    (n % p^3 = 0 ∧ m % p^3 = 0) ∨ (n % p^3 = 1 ∧ m % p^3 = 1) ∨
    (n % p^3 = 2 ∧ m % p^3 = 6) ∨ (n % p^3 = 6 ∧ m % p^3 = 2) := by
  rcases hc with ⟨u,v⟩|⟨u,v⟩ <;> rcases four_cases hp with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨congrArg Quad.a u,congrArg Quad.a v⟩
  · exact Or.inr (Or.inr (Or.inr ⟨congrArg Quad.b u,congrArg Quad.b v⟩))
  · exact Or.inr (Or.inl ⟨congrArg Quad.c u,congrArg Quad.c v⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨congrArg Quad.d u,congrArg Quad.d v⟩))
  · exact Or.inl ⟨congrArg Quad.a u,congrArg Quad.a v⟩
  · exact Or.inr (Or.inr (Or.inl ⟨congrArg Quad.b u,congrArg Quad.b v⟩))
  · exact Or.inr (Or.inl ⟨congrArg Quad.c u,congrArg Quad.c v⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨congrArg Quad.d u,congrArg Quad.d v⟩))

private theorem cross_exclusion {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hw : crossed (residues n 3) (residues m 3))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    {K L R a b d : ℕ} (hlm : n^L ≤ m^1000) (hum : m^1000 ≤ n^R)
    (hc : a ≤ 25 ∧ b ≤ 25 ∧ d ≤ 25)
    (data : CrossData K a b d) (hv : lowCheck K L R a b d = true) : False := by
  obtain ⟨A,B,D,hA,hB,hD,hz⟩ := data
  exact exclude_values hij hj hbad hik hk hbad' hx hy hlm hum hc hv hA hB hD
    (fun _ hp => hz _ _ (cross_positions hw hp))

theorem unique_pair {n m j k : ℕ}
    (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hw : placement (residues n 3)) (hv : placement (residues m 3))
    (hx : BandBounds (levels n)) (hy : BandBounds (levels m))
    (hac : 1475000 ≤ (levels n).a + (levels n).c)
    (hlt : n < m) : False := by
  by_cases heq : residues n 3 = residues m 3
  · exact unique_row hij hj hbad hik hk hbad' heq hw hx hy hlt
  have hz : crossed (residues n 3) (residues m 3) := by
    rcases hw with h|h <;> rcases hv with g|g
    · exact (heq (h.trans g.symm)).elim
    · exact Or.inl ⟨h,g⟩
    · exact Or.inr ⟨h,g⟩
    · exact (heq (h.trans g.symm)).elim
  have ha : (residues n 3).a = (residues m 3).a := by
    rcases hz with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  have hc : (residues n 3).c = (residues m 3).c := by
    rcases hz with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  have lo := cross_growth hij hj hbad hik hk hbad' hlt ha hc hx hy hac
  have top : m^1000 ≤ n^7000 := by
    rw [show 7000 = 7*1000 by decide, pow_mul]
    exact Nat.pow_le_pow_left (span_lt_seven hij hj hbad hik hk hbad' hx hy).le _
  rcases le_total (m^1000) (n^2004) with top0 | lo1
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo top0
      (by decide) cross₂ (by decide +kernel)
  rcases le_total (m^1000) (n^2520) with top1 | lo2
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo1 top1
      (by decide) cross₂ (by decide +kernel)
  rcases le_total (m^1000) (n^2701) with top2 | lo3
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo2 top2
      (by decide) cross₂ (by decide +kernel)
  rcases le_total (m^1000) (n^3014) with top3 | lo4
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo3 top3
      (by decide) cross₃ (by decide +kernel)
  rcases le_total (m^1000) (n^3568) with top4 | lo5
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo4 top4
      (by decide) cross₃ (by decide +kernel)
  rcases le_total (m^1000) (n^3956) with top5 | lo6
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo5 top5
      (by decide) cross₃ (by decide +kernel)
  rcases le_total (m^1000) (n^4079) with top6 | lo7
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo6 top6
      (by decide) cross₃ (by decide +kernel)
  rcases le_total (m^1000) (n^5067) with top7 | lo8
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo7 top7
      (by decide) cross₄ (by decide +kernel)
  rcases le_total (m^1000) (n^5412) with top8 | lo9
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo8 top8
      (by decide) cross₄ (by decide +kernel)
  rcases le_total (m^1000) (n^6048) with top9 | lo10
  · exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo9 top9
      (by decide) cross₆ (by decide +kernel)
  exact cross_exclusion hij hj hbad hik hk hbad' hz hx hy lo10 top
      (by decide) cross₆ (by decide +kernel)

end Erdos699.Peaks.Eight.ShortSpan
