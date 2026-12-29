module

public import Erdos699.Eight025FourthWide
public import Erdos699.Eight025OccupiedWide

/-!
# Propagation from the four unoccupied rows to all seventeen marks

The origin supplies an extra factor for the global height comparison.
The four occupied rows have exactly one mark each. Their large gcds
then force vanishing there by the bound on the small grid.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025
open Finset ShortSpan

set_option Elab.async false
set_option maxHeartbeats 250000

theorem Poly.all_marks (P : Poly) {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : Three.placement (residues n 3)) (he : markCount n j = 17)
    (hbound : (P.val n j).natAbs ≤ 2^145*n^4) (h0 : P.val 0 0 = 0)
    (hrows : ∀ t ∈ ({3,4,6,7} : Finset ℕ), ∀ s ∈ marks n j t, P.val t s = 0)
    (hsmall : ∀ t : ℕ, t < 8 → ∀ s : ℕ, s ≤ t → (P.val t s).natAbs ≤ 2^145) :
    P.val n j = 0 ∧ ∀ t : ℕ, t < 8 → ∀ s ∈ marks n j t, P.val t s = 0 := by
  have hn := P.force145 hij hj hbad hr hbound h0 hrows
  refine ⟨hn,?_⟩
  intro t ht s hs
  by_cases hf : t ∈ ({3,4,6,7} : Finset ℕ)
  · exact hrows t hf s hs
  have ho : t ∈ ({0,1,2,5} : Finset ℕ) := by
    clear * - ht hf
    simp only [mem_insert,mem_singleton] at hf ⊢
    omega
  have hst := mark_le hij hj hbad ht hs
  have hg := occupied_large145 hij hj hbad hr he.le ho hs
  have ht' : t ≤ n := by clear * - hij hj ht; omega
  have hs' : s ≤ j := by clear * - hij ht hst; omega
  have hd := P.grid_dvd (n:=n) (j:=j) (t:=t) (s:=s) ht' hs'
  rw [hn,zero_sub] at hd
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_neg] at hd'
  by_contra hne
  exact ((hsmall t ht s hst).trans_lt hg).not_ge
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd')

end Erdos699.Peaks.Eight.Quartic025
