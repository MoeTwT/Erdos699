module

public import Erdos699.SevenReduction
public import Erdos699.SevenOrder021

/-!
# The seventh column of Erdős problem 699

The residue argument forces every exceptional row to have order (0,2,1).
The joint estimates and interpolation bounds rule out that order.
-/

@[expose] public section
namespace Erdos699.Seven

theorem column_seven {n j : ℕ} (hij : 7 < j) (hj : j ≤ n/2) :
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p ∣ Nat.gcd (n.choose 7) (n.choose j) := by
  by_contra hbad
  have hb : Bad n := ⟨j,hij,hj,hbad⟩
  exact no021 hb (only021 hb)

end Erdos699.Seven
