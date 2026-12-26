module

public import Erdos699.SevenJointSources

/-!
# The arithmetic progression with 2 at n and 3 at n − 2

Reversing the endpoints preserves the product and the bound on the
difference between the product and the square of the middle term.
-/

@[expose] public section
namespace Erdos699.Seven.JointPade
open Peaks Peaks.Slots

theorem AP.holds021 {n d h : ℕ} (r : AP) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hs : AtSlots n 0 2 1) (hr : r.numeric d h) (hc : r.seed.common)
    (hp : r.mid.p = 5) (hq : r.left.p = 2) (hu : r.right.p = 3) :
    Holds d n r.source201 := by
  have he : (n-1)^2 = n*(n-2)+1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
    rw [show 2+a-1 = a+1 by omega, show 2+a-2 = a by omega]
    ring
  have hm : top n 7 r.mid.p ∣ n-1 := by rw [hp]; exact hs.2.2
  have hl : top n 7 r.left.p ∣ n := by rw [hq]; exact hs.1
  have hu' : top n 7 r.right.p ∣ n-2 := by rw [hu]; exact hs.2.1
  have ht := r.sound (X := (n-1)^2) (Y := n*(n-2)) hn
    (Nat.mul_pos (by omega) (by omega))
    (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 2)) (by omega) (by omega)
    (pow_dvd_pow_of_dvd hm 2) (mul_dvd_mul hl hu') hr hc
  simp only [Holds, Forest.Source.holds, source201, Cost.value, hp, hq, hu, one_mul] at ht ⊢
  rwa [add_comm]

end Erdos699.Seven.JointPade
