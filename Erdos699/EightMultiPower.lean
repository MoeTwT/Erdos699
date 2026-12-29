module

public import Erdos699.EightMultiAux

/-! # Product bounds from simultaneous contact with a small prime curve -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Multi
open MvPolynomial Finset

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 1000000000

private theorem absorb {a g n b k L : ℕ} (ha : 1 < a) (hn : a^100000000 ≤ n)
    (hL : 90000 + b*1000000 ≤ L*(k+1)) (hb : g^(k+1) ≤ a^8100000*n^b) :
    g^1000000 < n^L := by
  have hn' := (pow_pos (show 0 < a by omega) 100000000).trans_le hn
  have hh : (a^8100000)^1000000 < n^90000 := by
    have hh : (a^8100000)^100 < n^9 := by
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hn 9)
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right ha (by decide)
    rw [show 1000000 = 100*10000 by decide, pow_mul, show 90000 = 9*10000 by decide, pow_mul]
    exact Nat.pow_lt_pow_left hh (by decide)
  apply (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero k)).mp
  rw [← pow_mul, Nat.mul_comm 1000000, pow_mul]
  apply (Nat.pow_le_pow_left hb 1000000).trans_lt
  rw [mul_pow]
  refine (Nat.mul_lt_mul_of_pos_right hh (pow_pos (pow_pos hn' b) 1000000)).trans_le ?_
  rw [← pow_mul, ← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right hn' hL

private theorem overhead {b n u : ℕ} (hu : u ≤ 10000) :
    420^u * (2^8000011*n^b) ≤ 2^8100000*n^b := by
  rw [← Nat.mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  have hh : 420^u ≤ (2^9)^u := Nat.pow_le_pow_left (by decide) _
  refine (Nat.mul_le_mul_right (2^8000011) hh).trans ?_
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem product_bound {F : Biv} {P : Finset GridPt} {μ : GridPt → ℕ} {b k L n j : ℕ}
    (hn : 2^100000000 ≤ n) (hij : 8 < j) (hj : j ≤ n/2)
    (ha : Prime F) (df : F.totalDegree ≤ 10) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^4000)
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 59) (hm : ∀ p ∈ P, μ p ≤ k)
    (hrows : P.card * triangle k ≤ 17500)
    (hgap : (k+1)*(∑ p ∈ P, μ p) + 9 ≤ triangle b - triangle (b-F.totalDegree))
    (hloss : (k+1)*(P.card*P.card) ≤ 10000)
    (hL : 90000 + b*1000000 ≤ L*(k+1)) :
    (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2))^1000000 < n^L := by
  have hjn : j ≤ n := by clear hn; omega
  have hn8 : 8 ≤ n := hij.le.trans hjn
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hn8
  obtain ⟨G,hg,sg,bg,off,he⟩ := auxiliary df bf hp hμ hb hb' hm hrows hgap
  have hne : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := fun hG =>
    hg (Escape.standard_zero off (wide_decic_dvd hn ha df bf (sg.trans hb') bg hF hG))
  have hdiv (p : GridPt) (hq : p ∈ P) :
      (Nat.gcd (n-p.1) (j-p.2))^(k+1) ∣ (eval ![(n:ℤ),(j:ℤ)] G).natAbs := by
    obtain ⟨U,hu⟩ := he p hq
    exact local_dvd ((hp p hq).1.le.trans hn8) ((hp p hq).2.le.trans hij.le) hF hu
  have hd := grid_overlap_pow hn8 hij.le hp (le_refl P.card) hdiv
  have hc : (indices b).card ≤ 2^11 := by
    rw [size,triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
      (Nat.add_le_add_right hb' 2))).trans (by decide)
  have hv := grid_value sg bg hc hn0 hjn
  apply absorb (by decide : 1 < 2) hn hL
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    ((Nat.mul_le_mul_left _ hv).trans (overhead hloss))

end Erdos699.Peaks.Eight.Quint.Multi
