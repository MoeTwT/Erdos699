module

public import Erdos699.EightVariableContact
public import Erdos699.EightExtendedPower
public import Erdos699.EightWeightedCharge
import all Erdos699.EightExtendedPower
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gcd products with independent contact orders

Use the exact number of multiplier coefficients. Each point keeps the
quadratic saving from the local multiplicity of the prime curve.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.ExtendedContact
open MvPolynomial Finset Multi
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 2000000000

def Fits (P : Finset GridPt) (μ k : GridPt → ℕ) (d b : ℕ) : Prop :=
  (∑ p ∈ P, Multi.triangle (k p)) ≤ 32000000 ∧
  (40000000+25)*(∑ p ∈ P, Multi.triangle (k p)) <
    (Multi.triangle b - Multi.triangle (b-d))*(40000000-3*b) +
      (∑ p ∈ P, Multi.triangle (k p - μ p))*(40000000-4100)

variable {F : Biv} {P : Finset GridPt} {μ k : GridPt → ℕ} {b : ℕ}

theorem variable_auxiliary (df : F.totalDegree ≤ 27)
    (bf : ∀ d, (F.coeff d).natAbs ≤ 2^4000)
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k p)
    (hfit : Fits P μ k F.totalDegree b) :
    ∃ G : Biv, G ≠ 0 ∧ G.totalDegree ≤ b ∧ (∀ d, (G.coeff d).natAbs ≤ 2^40000000) ∧
      (∀ d ∈ G.support, ¬ MonomialOrder.degLex.degree F ≤ d) ∧
      ∀ p ∈ P, ∃ U : Biv, ∀ d : Exp2, d 0 + d 1 < k p+1 →
        (shiftAt (center p) G + U * shiftAt (center p) F).coeff d = 0 := by
  have ht (p : GridPt) (hq : p ∈ P) (i : Fin 2) : (center p i).natAbs ≤ 7 := by
    obtain ⟨h1,h2⟩ := hp p hq
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl|rfl <;> simp [center] <;> omega
  have hS (p : GridPt) (hq : p ∈ P) (d : Exp2) (hd : d ∈ Multi.allowed b F) (e : Exp2) :
      ((shiftAt (center p) (monomial d 1)).coeff e).natAbs ≤ 2^(3*b) := by
    have hd' := mem_indices.mp (mem_sdiff.mp hd).1
    exact (translate_monomial_le (ht p hq) d e).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 7+1) hd').trans (by
        rw [show 7+1 = 2^3 by decide,← pow_mul]))
  have hs : (Multi.allowed b F).card + ∑ p ∈ P, (indices (k p - μ p)).card < 2^25 := by
    have ht := hfit.1
    have h1 : (∑ p ∈ P, (indices (k p - μ p)).card) ≤ ∑ p ∈ P, Multi.triangle (k p) := by
      simp only [← Multi.size]
      refine sum_le_sum fun p _ => card_le_card fun e he => ?_
      exact mem_indices.mpr ((mem_indices.mp he).trans (Nat.sub_le ..))
    have h2 : (Multi.allowed b F).card ≤ 501501 := by
      rw [Multi.allowed_card hb]
      refine (Nat.sub_le _ _).trans ?_
      exact Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
        (Nat.add_le_add_right hb' 2))
    omega
  obtain ⟨G,hg,hsub,hv,hjet⟩ := variable_contact_of_bits P (Multi.allowed b F)
    (l:=fun p => k p - μ p) (k:=k) (C:=fun _ => 4100)
    (H:=3*b) (h:=40000000) (b:=25) (by omega) (fun _ _ => by decide)
    hμ (fun p hq => (Nat.sub_add_cancel (hm p hq)).le) hS
    (fun p hq => shift_bound (H:=4100) (by decide) df bf _ (ht p hq)) hs
    (by simp only [Multi.allowed_card hb,Multi.size,← sum_mul]; exact hfit.2)
  refine ⟨G,hg,?_,hv,fun _ hd => Multi.excludes (hsub hd),?_⟩
  · unfold totalDegree
    apply Finset.sup_le
    intro d hd
    rw [exp_sum]
    exact mem_indices.mp (mem_sdiff.mp (hsub hd)).1
  · intro p hq
    obtain ⟨U,hu⟩ := hjet p hq
    exact ⟨U,fun d hd => hu d (Nat.lt_succ_iff.mp hd)⟩

theorem variable_product {n j : ℕ}
    (hn : 2^1100000000 ≤ n) (hij : 8 < j) (hj : j ≤ n/2)
    (ha : Prime F) (df : F.totalDegree ≤ 27) (bf : ∀ d, (F.coeff d).natAbs ≤ 2^4000)
    (hF : eval ![(n:ℤ),(j:ℤ)] F = 0)
    (hp : ∀ p ∈ P, p.1 < 8 ∧ p.2 < 8)
    (hμ : ∀ p ∈ P, ∃ d ∈ (shiftAt (center p) F).support, d 0 + d 1 ≤ μ p)
    (hb : F.totalDegree ≤ b) (hb' : b ≤ 1000) (hm : ∀ p ∈ P, μ p ≤ k p)
    (hfit : Fits P μ k F.totalDegree b) (hloss : ∑ p ∈ P, (k p+1) ≤ 128000) :
    (∏ p ∈ P, Nat.gcd (n-p.1) (j-p.2) ^ (k p+1))^1000000 < n^(70000+b*1000000) := by
  have hjn : j ≤ n := by clear hn; omega
  have hn8 : 8 ≤ n := hij.le.trans hjn
  have hn0 : 0 < n := lt_of_lt_of_le (by decide) hn8
  obtain ⟨G,hg,sg,bg,off,he⟩ := variable_auxiliary df bf hp hμ hb hb' hm hfit
  have hne : eval ![(n:ℤ),(j:ℤ)] G ≠ 0 := fun hG =>
    hg (Escape.standard_zero off (extended_dvd hn ha df
      bf (sg.trans hb') bg hF hG))
  have hdiv (p : GridPt) (hq : p ∈ P) :
      (Nat.gcd (n-p.1) (j-p.2))^(k p+1) ∣ (eval ![(n:ℤ),(j:ℤ)] G).natAbs := by
    obtain ⟨U,hu⟩ := he p hq
    exact local_dvd ((hp p hq).1.le.trans hn8) ((hp p hq).2.le.trans hij.le) hF hu
  have hd := weighted_grid_overlap (m:=fun p => k p+1) hn8 hij.le hp hdiv
  have hc : (indices b).card ≤ 2^19 := by
    rw [Multi.size,Multi.triangle]
    exact (Nat.div_le_div_right (Nat.mul_le_mul (Nat.add_le_add_right hb' 1)
      (Nat.add_le_add_right hb' 2))).trans (by decide)
  have hv := grid_value sg bg hc hn0 hjn
  refine absorb (k:=0) (by decide : 1 < 2) hn (b:=b) (by omega) ?_
  rw [pow_one]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by decide) _) (Int.natAbs_pos.mpr hne)) hd).trans
    ((Nat.mul_le_mul_left _ hv).trans (overhead (le_refl 2) hloss))

end Erdos699.Peaks.Eight.Quint.ExtendedContact
