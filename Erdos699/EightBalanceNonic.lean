module

public import Erdos699.EightNonicChecked
public import Erdos699.EightNonicSound

/-! # Exclusion of a degree-nine prime equation at twenty-two marks -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Balance
open Finset MvPolynomial ShortSpan
open Solo (strongMarks strongCount)

set_option Elab.async false

theorem no_nine {n j : ℕ} {F : Biv} {μ : GridPt → ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (hc : strongCount n j = 22)
    (hf : Prime F) (hd : F.totalDegree = 9)
    (hm : ∀ p ∈ points n j, ∀ e : Exp2, e 0 + e 1 < μ p →
      (shiftAt (center p) F).coeff e = 0)
    (hpos : ∀ p ∈ points n j, 0 < μ p)
    (hfree : ∀ t ∈ ({3,4,6,7} : Finset ℕ), (∑ s ∈ strongMarks n j t, μ (t,s)) = 9)
    (hocc : 10 ≤ ∑ t ∈ ({0,1,2,5} : Finset ℕ), ∑ s ∈ strongMarks n j t, μ (t,s))
    (horigin : 2 ≤ ∑ s ∈ strongMarks n j 0, μ (0,s)) :
    False :=
  Nonic.reject Nonic.mem_six Nonic.mem_seven Nonic.checked (Nonic.data hij hj hbad hr hc hf hd hm hpos hfree hocc horigin)

end Erdos699.Peaks.Eight.Quint.Balance
