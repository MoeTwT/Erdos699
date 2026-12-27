module

public import Erdos699.EightCyclicIntegral
public import Erdos699.EightSignedPeaks

/-!
# The height bound excludes the only placement with a repeated position
-/

@[expose] public section
namespace Erdos699.CyclicEight
open OAI.NumberTheory.Beal.Cyclic Erdos699.Peaks.Eight

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1000000000

theorem exclude_of_global (global : Global Shape.Local)
    {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hr : hasCollision (residues n 3)) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
  by_contra hbad
  have h := repeated_residues hij hj hbad hr le_rfl (by decide)
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hl⟩ := repeated_signed_peaks hij hj hbad hr
  obtain ⟨h₁,h₂⟩ := integral_upper global (large hij hj hbad) (by omega)
    (congrArg Erdos699.Peaks.Nine.Quad.a h) (congrArg Erdos699.Peaks.Nine.Quad.b h)
    (congrArg Erdos699.Peaks.Nine.Quad.c h) (congrArg Erdos699.Peaks.Nine.Quad.d h)
    ha hb hc hd
  exact hl.elim (fun e => e.not_ge h₁) (fun e => e.not_ge h₂)

end Erdos699.CyclicEight
