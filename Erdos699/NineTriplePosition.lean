module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Linear multiples for three prescribed positions

The absolute differences |a−c| and |a−b| give nonnegative multipliers.
The sign of the first difference determines the multiplier of n−a.
Only a ≠ c is needed to make the second multiple positive.
-/

@[expose] public section
namespace Erdos699.Pade.Triple

theorem positions {n a b c : ℕ} (hn : 9 ≤ n) (ha : a < 9) (hb : b < 9)
    (hc : c < 9) (hac : a ≠ c) :
    ∃ (X : ℤ) (Y Z s : ℕ), (↑(n-a) : ℤ) ∣ X ∧ n-b ∣ Y ∧ n-c ∣ Z ∧
      0 < Y ∧ Y ≤ 8*n ∧ Z ≤ 8*n ∧ s ≤ 1 ∧ (-1 : ℤ)^s * ((Y : ℤ) - X) = Z := by
  obtain ⟨u,v,s,w,hu,hu',hv,hs,he⟩ :
      ∃ (u v s : ℕ) (w : ℤ), 0 < u ∧ u ≤ 8 ∧ v ≤ 8 ∧ s ≤ 1 ∧
        (-1 : ℤ)^s * ((u : ℤ) * ((n : ℤ)-b) - ((n : ℤ)-a)*w) =
        (v : ℤ) * ((n : ℤ)-c) := by
    rcases lt_or_gt_of_ne hac with h | h
    · rcases le_total a b with h' | h'
      · refine ⟨c-a,b-a,0,(c : ℤ)-b,by omega,by omega,by omega,by decide,?_⟩
        rw [Nat.cast_sub h.le, Nat.cast_sub h']
        ring
      · refine ⟨c-a,a-b,1,(c : ℤ)-b,by omega,by omega,by omega,by decide,?_⟩
        rw [Nat.cast_sub h.le, Nat.cast_sub h']
        ring
    · rcases le_total a b with h' | h'
      · refine ⟨a-c,b-a,1,(b : ℤ)-c,by omega,by omega,by omega,by decide,?_⟩
        rw [Nat.cast_sub h.le, Nat.cast_sub h']
        ring
      · refine ⟨a-c,a-b,0,(b : ℤ)-c,by omega,by omega,by omega,by decide,?_⟩
        rw [Nat.cast_sub h.le, Nat.cast_sub h']
        ring
  refine ⟨(↑(n-a) : ℤ)*w,u*(n-b),v*(n-c),s,⟨w,rfl⟩,⟨u,Nat.mul_comm _ _⟩,
    ⟨v,Nat.mul_comm _ _⟩,Nat.mul_pos hu (by omega),Nat.mul_le_mul hu' (Nat.sub_le _ _),
    Nat.mul_le_mul hv (Nat.sub_le _ _),hs,?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : b ≤ n),
    Nat.cast_sub (by omega : a ≤ n), Nat.cast_sub (by omega : c ≤ n)]
  exact he

end Erdos699.Pade.Triple
