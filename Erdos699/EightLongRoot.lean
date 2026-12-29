module

public import Erdos699.EightLongNarrow
public import Erdos699.EightLongHeight
public import Erdos699.EightBalanceWidth

/-!
# A degree-twelve obstruction for a small equation at any 5102 candidate

The argument uses no bound on the number of marks.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Geo
open MvPolynomial ShortSpan Wide

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

theorem at_twelve {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (h : residues n 3 = ⟨5,1,0,2⟩) (h7 : Sweep.verified 7) (h8 : Sweep.verified 8)
    {G : Biv} (hg : G ≠ 0) (hd : G.totalDegree ≤ 13)
    (hb : ∀ d, (G.coeff d).natAbs ≤ 2^2710) (hz : eval ![(n:ℤ),(j:ℤ)] G = 0) :
    ∃ F μ, Equation n j 3000 F μ ∧ F.totalDegree = 12 ∧ FullRows (sectionOrder μ) 12 ∧
      sectionOrder μ 0 = 3 ∧ sectionOrder μ 1 = 4 ∧
      sectionOrder μ 2 = 4 ∧ sectionOrder μ 5 = 3 := by
  obtain ⟨F,hf,hdiv,hz'⟩ := prime_at_root _ hg hz
  have hi := (totalDegree_le_of_dvd_of_isDomain hdiv hg).trans hd
  have ht : ∀ d, (F.coeff d).natAbs ≤ 2^2900 :=
    factor_height_bits hg (hd.trans (by decide)) hb hdiv
  have lo : 9 ≤ F.totalDegree := by
    by_contra! hs
    exact Balance.small_value hij hj hbad (Or.inr (Or.inl h)) h7 h8 hf.ne_zero
      (Nat.le_of_lt_succ hs) (fun e => (ht e).trans
        (Nat.pow_le_pow_right (by decide) (by decide))) hz'
  obtain ⟨μ,c⟩ := equation_of_prime hf lo (hi.trans (by decide))
    (by decide : 600 ≤ 3000) (by decide) ht hz'
  exact ⟨F,μ,c,narrow hij hj hbad h c hi⟩

end Erdos699.Peaks.Eight.Quint.Geo
