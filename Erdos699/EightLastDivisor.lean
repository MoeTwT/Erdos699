module

public import Erdos699.EightOrders74

/-!
# Large common factor of the two endpoint binomial coefficients

For a bad row from column seven onwards, removing the factors 2, 3, 5 and 7
from n - 7 costs a divisor of 420. The remaining factor divides both endpoint
binomial coefficients and is coprime to the middle coefficient.
-/

@[expose] public section
namespace Erdos699.CyclicEight

set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

private theorem last_small : ∀ a ∈ rowClasses74, Nat.gcd (a+9261000-7) 9261000 ∣ 420 := by
  decide +kernel

private theorem transfer {n j q : ℕ} (hj : 8 ≤ j) (hd : q ∣ n.choose 8)
    (hcop : q.Coprime (n.choose j)) : q ∣ j.choose 8 := by
  apply hcop.dvd_of_dvd_mul_left
  rw [Nat.choose_mul hj]
  exact dvd_mul_of_dvd_left hd _

theorem last_factor {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ d q : ℕ, n-7 = d*q ∧ d ∣ 420 ∧ q.Coprime 210 ∧ q.Coprime (n.choose j) ∧
      q ∣ Nat.gcd (j.choose 8) ((n-j).choose 8) := by
  obtain rfl := failure_ge_seven hi hij hj hbad
  have hm : n%9261000+9261000-7 ≡ n-7 [MOD 9261000] := by
    apply Nat.ModEq.add_right_cancel' 7
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
    exact (Nat.ModEq.add (Nat.mod_modEq n 9261000) (dvd_refl 9261000).modEq_zero_nat).trans
      (by rw [Nat.add_zero])
  let d := Nat.gcd (n-7) 9261000
  let q := (n-7)/d
  have hd : d ∣ 420 := by
    have h := last_small _ (cover74 hij hj hbad le_rfl (by decide)).1
    rw [hm.gcd_eq] at h
    exact h
  have hp : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have he : d*q = n-7 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hc : q.Coprime 210 := by
    have hs : q.Coprime (9261000/d) := Nat.coprime_div_gcd_div_gcd hp
    apply Nat.Coprime.of_dvd_right _ hs
    apply (Nat.mul_dvd_mul_iff_right hp).mp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right (n-7) 9261000)]
    exact (Nat.mul_dvd_mul_left 210 hd).trans (by decide)
  have h8 : q ∣ n.choose 8 := by
    have hc8 : q.Coprime 8 := Nat.Coprime.of_dvd_right (by decide : 8 ∣ 210^3) (hc.pow_right 3)
    apply hc8.dvd_of_dvd_mul_right
    rw [show n.choose 8 * 8 = n.choose 7 * (n-7) from Nat.choose_succ_right_eq n 7, ← he]
    exact dvd_mul_of_dvd_right (dvd_mul_left q d) _
  have hcj : q.Coprime (n.choose j) := by
    apply Nat.coprime_of_dvd
    intro p hp' hpq hpj
    have hp8 : 8 ≤ p := by
      by_contra! h
      have hs : ∀ r ∈ Finset.range 8, Nat.Prime r → r ∣ 210 := by decide
      exact hp'.coprime_iff_not_dvd.mp (hc.of_dvd_left hpq) (hs p (Finset.mem_range.mpr h) hp')
    exact hbad ⟨p,hp',hp8,Nat.dvd_gcd (hpq.trans h8) hpj⟩
  refine ⟨d,q,he.symm,hd,hc,hcj,Nat.dvd_gcd (transfer (by omega) h8 hcj) ?_⟩
  apply transfer (n:=n) (by omega) h8
  rwa [Nat.choose_symm (by omega : j ≤ n)]

theorem last_divisibilities {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n-7) (n.choose j) ∣ 420 ∧
    n-7 ∣ 420 * Nat.gcd (j.choose 8) ((n-j).choose 8) := by
  obtain ⟨d,q,he,hd,_,hc,hq⟩ := last_factor hi hij hj hbad
  refine ⟨?_, by rw [he]; exact Nat.mul_dvd_mul hd hq⟩
  apply dvd_trans _ hd
  have h := hc.symm.of_dvd_left (Nat.gcd_dvd_right (n-7) (n.choose j))
  apply h.dvd_of_dvd_mul_right
  rw [← he]
  exact Nat.gcd_dvd_left _ _

/-- Either failed divisibility gives the original conclusion in every column from seven. -/
theorem last_divisor_ge_seven {n i j : ℕ} (hi : 7 ≤ i) (hij : i < j) (hj : j ≤ n/2)
    (ht : (¬ Nat.gcd (n-7) (n.choose j) ∣ 420) ∨
      (¬ n-7 ∣ 420 * Nat.gcd (j.choose 8) ((n-j).choose 8))) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hbad
  obtain ⟨h₁,h₂⟩ := last_divisibilities hi hij hj hbad
  exact ht.elim (fun h => h h₁) (fun h => h h₂)

end Erdos699.CyclicEight
