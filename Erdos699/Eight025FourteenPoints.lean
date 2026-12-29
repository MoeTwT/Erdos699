module

public import Erdos699.Eight025Pigeonhole
public import Erdos699.Eight025Monomial
public import Erdos699.Eight025SmallQuarticTools

/-!
# Interpolating an arbitrary set of fourteen grid points

Center the variables at three. The weighted coefficient box contains
2^1975 choices, whereas fourteen evaluations have at most 2^1974 images.
Both bounds matter here. The resulting polynomial has usable estimates
at the large point and on a slightly enlarged grid for finite differences.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Box
open Finset
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem fourteen_points {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 14)
    (hgrid : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) :
    ∃ P : Poly, (∃ X Y : ℤ, P.val X Y ≠ 0) ∧ (∀ p ∈ S, P.val p.1 p.2 = 0) ∧
      (∀ n j : ℕ, 8 ≤ n → j ≤ n → (P.val n j).natAbs ≤ 2^145*n^4) ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) := by
  let w (p : ℕ × ℕ) := mono ((p.1:ℤ)-3) ((p.2:ℤ)-3)
  have hw (p : ℕ × ℕ) (hp : p ∈ S) (i : Fin 15) : (w p i).natAbs ≤ 2^(cost i) := by
    have := hgrid p hp
    simpa only [one_pow,mul_one] using mono_bound (by decide : 1 ≤ 1)
      (by omega : ((p.1:ℤ)-3).natAbs ≤ 4*1) (by omega : ((p.2:ℤ)-3).natAbs ≤ 4*1) i
  obtain ⟨a,hne,hc,hz⟩ := pigeonhole hs cost_sum cost_le hw
  refine ⟨(pack a).shift,?_,?_,?_,?_⟩
  · obtain ⟨x,y,hxy⟩ := Poly.exists_ne_zero (pack_ne hne)
    exact ⟨x+3,y+3,by rw [Poly.shift_val,add_sub_cancel_right,add_sub_cancel_right]; exact hxy⟩
  · intro p hp
    rw [Poly.shift_val,val_pack]
    exact hz p hp
  · intro n j hn hj
    rw [Poly.shift_val]
    exact (height hc (by omega : 1 ≤ n) (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (by decide : 2^141 ≤ 2^145))
  intro t ht s hs'
  rw [Poly.shift_val]
  exact (height hc (by decide : 1 ≤ 2) (by omega) (by omega)).trans (by decide)

end Erdos699.Peaks.Eight.Quartic025.Box
