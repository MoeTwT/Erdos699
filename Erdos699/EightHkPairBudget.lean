module

public import Erdos699.EightHkBudget

/-!
# Numerator bounds and integer tests when one pole is omitted

The row size and all four multiplicities share a common factor R.
One of the odd poles has multiplicity zero. Its rank test is still
indexed by all four points, so the same factorial estimates apply.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Hk
open Nine Nine.Combine FourPoint Six2061
set_option maxHeartbeats 2600000

def PairRank (m₀ m₁ m₂ m₃ k r B : ℕ) : Prop :=
  ∀ {R A : ℕ}, r ≤ R → 0 < A →
    (∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 9 < p) →
      (∏ p ∈ s, p^(best ![m₀*R,m₁*R,m₂*R,m₃*R] p (k*R))) ≤ A * (∏ p ∈ s, p)^2) →
    (B:ℝ)/1000000 * ((k*R:ℕ):ℝ) * ((10000*R:ℕ):ℝ) ≤ Real.log (A:ℝ)

def pairPrice (u v z k h a b d : ℕ) : ℕ :=
  Six2061.peak (u*2079441543 - (h*1000)*a) (k*2079441540) +
  Six2061.peak (v*2197224578 - (h*1000)*b) (k*2197224577) +
  Six2061.peak (z*1945910150 - (h*1000)*d) (k*1945910149)

theorem pairPrice_anti {u v z k h a b d a' b' d' : ℕ} (hk : 0 < k)
    (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') :
    pairPrice u v z k h a' b' d' ≤ pairPrice u v z k h a b d := by
  unfold pairPrice
  exact Nat.add_le_add (Nat.add_le_add
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ ha) _))
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hb) _)))
    (peak_mono (by omega) (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hd) _))

theorem pair_corner_valid {x t : Quad} {u v z k h C : ℕ} (hk : 0 < k)
    (hw : C ≤ pairPrice u v z k h x.a x.b x.d)
    (ht : pairPrice u v z k h t.a t.b t.d < C) : (cornerRow t).holds x := by
  simp only [cornerRow, Row.holds, Row.value, one_mul, zero_mul, Nat.zero_min, Nat.add_zero]
  by_contra! h'
  have ha : t.a ≤ x.a := by omega
  have hb : t.b ≤ x.b := by omega
  have hd : t.d ≤ x.d := by omega
  exact (not_lt_of_ge (hw.trans (pairPrice_anti hk ha hb hd))) ht

theorem pair_corners_valid {x : Quad} {u v z k h C : ℕ} {ts : List Quad} (hk : 0 < k)
    (hw : C ≤ pairPrice u v z k h x.a x.b x.d)
    (ht : ts.all (fun t => decide (pairPrice u v z k h t.a t.b t.d < C)) = true) :
    ProductTree.Valid (ts.map cornerRow) x := by
  intro r hr
  obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hr
  exact pair_corner_valid hk hw (of_decide_eq_true (List.all_eq_true.mp ht t hm))

end Erdos699.Peaks.Eight.Hk
