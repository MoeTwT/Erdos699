module

public import Erdos699.EightTangentMissing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Splitting the missing product across the triangular grid

The two directions may be chosen independently in each cell. Grouping
first by the residue of n and then by that of j preserves all factors.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1800000

def cellSet (n j t s : ℕ) : Finset ℕ :=
  (((n.choose 8).primeFactors.filter (fun p => 8 < p)).filter
    (fun p => slot n p = t)).filter (fun p => j % top n 8 p = s)

def cellMass (n j t s : ℕ) (V : Field) : ℕ :=
  ∏ p ∈ cellSet n j t s, p^(depth n 8 p - taken V n j p t s (depth n 8 p))

theorem cellMass_pos (n j t s : ℕ) (V : Field) : 0 < cellMass n j t s V := by
  apply prod_pos
  intro p hp
  have h := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  exact pow_pos (Nat.zero_lt_of_lt h) _

private theorem taken_le {n j p t s e : ℕ} {V W : Field}
    (h : ∀ u < 2, V t s u = W t s u) : taken V n j p t s e ≤ taken W n j p t s e := by
  apply Nat.findGreatest_mono_left
  intro r hr
  rcases hr with hz|⟨u,hu,hc,hd⟩
  · exact Or.inl hz
  rw [h u hu] at hc hd
  exact Or.inr ⟨u,hu,hc,hd⟩

theorem cellMass_congr {n j t s : ℕ} {V W : Field}
    (h : ∀ u < 2, V t s u = W t s u) : cellMass n j t s V = cellMass n j t s W := by
  apply prod_congr rfl
  intro p _
  have he : taken V n j p t s (depth n 8 p) = taken W n j p t s (depth n 8 p) :=
    le_antisymm (taken_le h) (taken_le (fun u hu => (h u hu).symm))
  rw [he]

theorem missing_eq_cells {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (V : Field) : missing n j V =
      ∏ t ∈ range 8, ∏ s ∈ range (t+1), cellMass n j t s V ^ (orders t / 3) := by
  let S := (n.choose 8).primeFactors.filter (fun p => 8 < p)
  have hrow : ∀ p ∈ S, slot n p ∈ range 8 :=
    fun p _ => mem_range.mpr (slot_lt n p)
  unfold missing
  rw [← prod_fiberwise_of_maps_to (g:=slot n) hrow (missingFactor n j V)]
  apply prod_congr rfl
  intro t ht
  have hcol : ∀ p ∈ S.filter (fun p => slot n p = t), j % top n 8 p ∈ range (t+1) := by
    intro p hp
    obtain ⟨hS,hpt⟩ := mem_filter.mp hp
    obtain ⟨hfac,h8⟩ := mem_filter.mp hS
    obtain ⟨hp',hd,hz⟩ := Nat.mem_primeFactors.mp hfac
    have he : 0 < depth n 8 p :=
      ((hp'.dvd_iff_one_le_factorization hz).mp hd).trans
        (short_valuation (by omega : 8 < n) hp')
    have hdiv : top n 8 p ∣ n-t := hpt ▸ slot_dvd n p
    exact mem_range.mpr (Nat.lt_succ_of_le
      (LiftDigit.label_of_top hij hj hbad hp' h8 (mem_range.mp ht) hdiv he).2.1)
  rw [← prod_fiberwise_of_maps_to (g:=fun p => j % top n 8 p) hcol (missingFactor n j V)]
  apply prod_congr rfl
  intro s _
  rw [cellMass, ← prod_pow]
  apply prod_congr rfl
  intro p hp
  obtain ⟨hrow',hs⟩ := mem_filter.mp hp
  have ht' := (mem_filter.mp hrow').2
  simp only [missingFactor, ht', hs]

end Erdos699.Peaks.Eight.Quint.Pencil
