module

public import Erdos699.Eight025FourteenPoints

/-!
# A quartic through thirteen grid points and a fixed point at infinity

Use the fourteenth evaluation to impose a zero coefficient on Y⁴.
Consequently four distinct roots on any vertical line give a cubic
quotient. The size bounds are the same as for fourteen ordinary points.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quartic025.Box
open Finset
set_option Elab.async false
set_option maxHeartbeats 1500000

theorem thirteen_vertical {S : Finset (ℕ × ℕ)} (hs : S.card ≤ 13)
    (hgrid : ∀ p ∈ S, p.1 < 8 ∧ p.2 < 8) :
    ∃ P : Poly, P.k = 0 ∧ (∃ X Y : ℤ, P.val X Y ≠ 0) ∧ (∀ p ∈ S, P.val p.1 p.2 = 0) ∧
      (∀ n j : ℕ, 8 ≤ n → j ≤ n → (P.val n j).natAbs ≤ 2^145*n^4) ∧
      (∀ t : ℕ, t < 12 → ∀ s : ℕ, s < 12 → (P.val t s).natAbs ≤ 2^145) := by
  let z : ℕ × ℕ := (8,0)
  let w (p : ℕ × ℕ) (i : Fin 15) : ℤ :=
    if p = z then (if i = 0 then 1 else 0) else mono ((p.1:ℤ)-3) ((p.2:ℤ)-3) i
  have hz (p : ℕ × ℕ) (hp : p ∈ S) : p ≠ z := by
    rintro rfl
    exact (show ¬ z.1 < 8 by exact lt_irrefl 8) (hgrid z hp).1
  have hw (p : ℕ × ℕ) (hp : p ∈ insert z S) (i : Fin 15) :
      (w p i).natAbs ≤ 2^(cost i) := by
    rcases mem_insert.mp hp with rfl|hm
    · simp only [w,ite_eq_left rfl]
      split <;> simp
      exact Nat.one_le_pow _ _ (by decide)
    simp only [w, ite_eq_right (hz p hm)]
    have := hgrid p hm
    simpa only [one_pow,mul_one] using mono_bound (by decide : 1 ≤ 1)
      (by omega : ((p.1:ℤ)-3).natAbs ≤ 4*1) (by omega : ((p.2:ℤ)-3).natAbs ≤ 4*1) i
  have hcard : (insert z S).card ≤ 14 := (card_insert_le ..).trans (Nat.succ_le_succ hs)
  obtain ⟨a,hne,hc,hzero⟩ := pigeonhole hcard cost_sum cost_le hw
  refine ⟨(pack a).shift,?_,?_,?_,?_,?_⟩
  · change a 0 = 0
    simpa [w] using hzero z (mem_insert_self ..)
  · obtain ⟨x,y,hxy⟩ := Poly.exists_ne_zero (pack_ne hne)
    exact ⟨x+3,y+3,by rw [Poly.shift_val,add_sub_cancel_right,add_sub_cancel_right]; exact hxy⟩
  · intro p hp
    rw [Poly.shift_val,val_pack]
    simpa only [w,ite_eq_right (hz p hp)] using hzero p (mem_insert_of_mem hp)
  · intro n j hn hj
    rw [Poly.shift_val]
    exact (height hc (by omega : 1 ≤ n) (by omega) (by omega)).trans
      (Nat.mul_le_mul_right _ (by decide : 2^141 ≤ 2^145))
  intro t ht s hs'
  rw [Poly.shift_val]
  exact (height hc (by decide : 1 ≤ 2) (by omega) (by omega)).trans (by decide)

end Erdos699.Peaks.Eight.Quartic025.Box
