module

public import Erdos699.ThirdTransfer
public import Erdos699.NineResidues

/-!
# Shifted divisors on the last ninth-column placement

The residue of n makes both n−5 and n−7 coprime to 2·3·5·7. The
transfer to the first six and eight factors also holds at n−j.
-/

@[expose] public section
namespace Erdos699

private theorem nine_large_base {n q : ℕ} (hr : n % 25200 = 8976) (hq : q.Prime)
    (hd : q ∣ n-5 ∨ q ∣ n-7) : 9 < q := by
  by_contra! h
  have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
    interval_cases q <;> norm_num at hq <;> norm_num
  rcases hq' with rfl|rfl|rfl|rfl <;> omega

/-- Each side of the row obeys the short offset-five constraint and a joint
constraint with both large divisors in the eight-term product. -/
theorem nine_transfer_at {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    (n-5 ∣ j.choose 6 ∧ (n-5)*(n-7) ∣ j.choose 8) ∧
    (n-5 ∣ (n-j).choose 6 ∧ (n-5)*(n-7) ∣ (n-j).choose 8) := by
  have hr := nine_residues (by omega) (nine_locations hij hj hbad)
  have h5 := transfer_shift_both (t:=5) (by decide : 5 < 9) hij.le hj (dvd_refl (n-5))
    (fun _ hq h => nine_large_base hr hq (.inl h)) hbad
  have hd : (n-5)*(n-7) ∣ n.descFactorial 8 := by
    rw [mul_comm, Nat.descFactorial_succ]
    apply Nat.mul_dvd_mul (dvd_refl _)
    apply Dvd.dvd.trans _ (desc_mono_dvd n (by decide : 6 ≤ 7))
    rw [Nat.descFactorial_succ]
    exact dvd_mul_right _ _
  have hp : ∀ q : ℕ, q.Prime → q ∣ (n-5)*(n-7) → 9 < q :=
    fun _ hq h => nine_large_base hr hq (hq.dvd_mul.mp h)
  exact ⟨⟨h5.1, transfer_initial_choose (by decide : 8 ≤ 9) hij.le hd hp hbad⟩,
    ⟨h5.2, transfer_initial_choose (j:=n-j) (by decide : 8 ≤ 9) (by omega) hd hp
      (by rwa [Nat.choose_symm (by omega : j ≤ n)])⟩⟩

/-- The offset-four divisor gives a gap growing with n around n/3. -/
theorem nine_third_distance {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j)) :
    n-4 ≤ 4 * (Nat.dist (3*j) n + 8)^5 := by
  have hr := nine_residues (by omega) (nine_locations hij hj hbad)
  have hpr : ∀ q : ℕ, q.Prime → q ∣ (n-4)/4 → 9 < q := by
    intro q hq hd
    by_contra! h
    interval_cases q <;> norm_num at hq <;> omega
  have hd : (n-4)/4 ∣ n-4 := ⟨4, by omega⟩
  have h := third_transfer_bound (by decide : 4 < 9) hij.le hj hd (by omega) hpr hbad
  change (n-4)/4 ≤ (Nat.dist (3*j) n + 8)^5 at h
  omega

end Erdos699
