module

public import Erdos699.EightUniform

/-!
# A required prime power in the predecessor of the row

Already the 79 original placements contain position one. The uniform placement
theorem gives the same conclusion at every admissible exponent.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Erdos699.Peaks.Eight

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem one_in_table :
    ∀ w ∈ rowClasses.map (fun r => residues r 3),
      w.a = 1 ∨ w.b = 1 ∨ w.c = 1 ∨ w.d = 1 := by
  decide +kernel

theorem offset_one_power {n i j k : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hk : 3 ≤ k) (hk' : k ≤ 1500000) :
    2^k ∣ n-1 ∨ 3^k ∣ n-1 ∨ 5^k ∣ n-1 ∨ 7^k ∣ n-1 := by
  obtain rfl := failure_ge_seven hi hij hj hbad
  have h := one_in_table _ (rowClasses_check.2.2.2 _ (residues_mem hij hj hbad hk hk'))
  change n % 2^k = 1 ∨ n % 3^k = 1 ∨ n % 5^k = 1 ∨ n % 7^k = 1 at h
  have aux {P : ℕ} (he : n % P = 1) : P ∣ n-1 := by
    rw [← he]
    exact Nat.dvd_sub_mod n
  exact h.imp aux (Or.imp aux (Or.imp aux aux))

theorem offset_one_coprime {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hc : (n-1).Coprime 210) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  have small {p : ℕ} (hp : p.Prime) (hd : p ∣ 210) (he : p^3 ∣ n-1) : False :=
    hp.coprime_iff_not_dvd.mp (hc.of_dvd_left ((dvd_pow_self p (by decide : 3 ≠ 0)).trans he)) hd
  rcases offset_one_power hi hij hj hbad (le_refl 3) (by decide) with h|h|h|h
  · exact small (by decide) (by decide) h
  · exact small (by decide) (by decide) h
  · exact small (by decide) (by decide) h
  · exact small (by decide) (by decide) h

end Erdos699.CyclicEight
