module

public import Erdos699.EightJointSlots

/-!
# Exact heights at an occupied position among the first eight entries
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Flip
open Slots Nine Finset

theorem transfer {n t p : ℕ} (hn : 14 ≤ n) (ht : t < 8) (hp : p ∈ indices 8)
    (hd : top n 9 p ∣ n-t) :
    low 9 1000000 n p = low 8 1000000 n p ∧ top n 8 p ∣ n-t := by
  have he : depth n 9 p = depth n 8 p := by
    apply le_antisymm
    · have hpr := (mem_filter.mp hp).2
      exact ((hpr.pow_dvd_iff_le_factorization (by omega : n-t ≠ 0)).mp hd).trans
        (le_sup (f:=fun s => (n-s).factorization p) (mem_range.mpr ht))
    exact Finset.sup_le (fun s hs => le_sup
      (f:=fun u => (n-u).factorization p) (range_mono (by decide : 8 ≤ 9) hs))
  unfold low levelAt top
  unfold top at hd
  rw [he] at hd ⊢
  exact ⟨rfl, hd⟩

end Erdos699.Peaks.Eight.AP.Flip
