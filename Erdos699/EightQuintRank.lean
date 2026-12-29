module

public import Erdos699.EightQuintBox
public import Erdos699.EightSoloCurveRows
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Replacing a quintic without losing a vanishing coefficient

Restrict to the twenty monomials other than a specified one. If a
nonzero equation exists on this set, at most nineteen grid conditions
suffice to imply all the others. This removes any height restriction
from the uniqueness argument.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1200000

private def row (p : ℕ × ℕ) (d : Exp2) : ℤ :=
  ∏ i, ![(p.1:ℤ),(p.2:ℤ)] i ^ d i

private theorem evaluate_away {P : Biv} (hp : P.totalDegree ≤ 5)
    {a : Exp2} (ha : P.coeff a = 0) (p : ℕ × ℕ) :
    (∑ d ∈ (indices 5).erase a, row p d * P.coeff d) =
      eval ![(p.1:ℤ),(p.2:ℤ)] P := by
  have hs : P.support ⊆ (indices 5).erase a := by
    intro d hd
    exact mem_erase.mpr ⟨fun e => mem_support_iff.mp hd (e.symm ▸ ha), support_le hp hd⟩
  rw [eval_eq']
  have h := sum_subset (f := fun d => P.coeff d * row p d) hs
    (fun d _ h => by rw [notMem_support_iff.mp h,zero_mul])
  exact (sum_congr rfl fun d _ => mul_comm (row p d) (P.coeff d)).trans h.symm

theorem shrink_missing (S : Finset (ℕ × ℕ)) (hg : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8)
    {P : Biv} (hne : P ≠ 0) (hp : P.totalDegree ≤ 5) {a : Exp2}
    (ha : a ∈ indices 5) (hc : P.coeff a = 0)
    (hz : ∀ p ∈ S, eval ![(p.1:ℤ),(p.2:ℤ)] P = 0) :
    ∃ Q : Biv, Q ≠ 0 ∧ Small Q ∧ Q.coeff a = 0 ∧
      ∀ p ∈ S, eval ![(p.1:ℤ),(p.2:ℤ)] Q = 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hne
  have hm : d ∈ (indices 5).erase a :=
    mem_erase.mpr ⟨fun e => mem_support_iff.mp hd (e.symm ▸ hc), support_le hp hd⟩
  obtain ⟨T,ht,hcard,hspan⟩ := Quartic025.Box.select_fewer S ((indices 5).erase a) row
    P.coeff ⟨d,hm,mem_support_iff.mp hd⟩ (fun p h => (evaluate_away hp hc p).trans (hz p h))
  rw [card_erase_of_mem ha,indices_five] at hcard
  obtain ⟨Q,hq,hc',⟨e,_,he⟩,hz'⟩ := one_quintic (S:=T) hcard (fun p h => hg p (ht h)) ha
  refine ⟨Q,support_nonempty.mp ⟨e,mem_support_iff.mpr he⟩,hq,hc',?_⟩
  intro p h
  rw [← evaluate_away hq.1 hc']
  exact hspan Q.coeff (fun r hr => (evaluate_away hq.1 hc' r).trans (hz' r hr)) p h

end Erdos699.Peaks.Eight.Quint
