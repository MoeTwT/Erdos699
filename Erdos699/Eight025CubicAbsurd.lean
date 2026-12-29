module

public import Erdos699.Eight025CubicGrid
public import Erdos699.Eight025CubicSplit

/-! # Excluding the specified three-triple configuration -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025
open ShortSpan

theorem cubic_paid_absurd {n j t u v w : ℕ} {A B C : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (ha : Supported n j t A) (hb : Supported n j u B) (hc : Rich n j v C)
    (hw : Conic025.Paid n j w) : False := by
  obtain ⟨e,f,g,hef,hf,hg,hn,h0,h1,hvc,hbig⟩ := cubic_grid_paid hij hj hbad hr ho ha hb hc hw
  exact impossible ho ha.1 hb.1 hc.1 hef hf hg hij hj hn h0 h1 hvc hbig

theorem cubic_absurd {n j t u v w : ℕ} {A B C : Tri} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (ho : ordering t u v w)
    (ha : Supported n j t A) (hb : Supported n j u B) (hc : Rich n j v C)
    (hw : (Conic025.largeRow n w).card ≤ 2) : False := by
  exact cubic_paid_absurd hij hj hbad hr ho ha hb hc
    (Conic025.paid_of_two hij hj hbad hr (by unfold ordering at ho; simp; omega) hw)

end Erdos699.Peaks.Eight.Cubic025
