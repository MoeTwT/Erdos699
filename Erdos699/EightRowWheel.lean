module

public import Erdos699.EightRowClasses

/-!
# Cofactors of rows supported on the four small primes

The order of each of 2, 3, 5 and 7 away from its own prime component
of 12600 divides 60. Thus a factor p^(3+e) has period 60 modulo 12600,
even on the component dividing p. A test on the 79 certified classes
identifies the only possible cofactor of a smooth row.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option maxHeartbeats 12000000
set_option maxRecDepth 60000

private theorem reduce_exp {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (e : ℕ) :
    ∃ t < 60, p^(3+e) ≡ p^(3+t) [MOD 12600] := by
  have step : p^(3+60) ≡ p^3 [MOD 12600] := by
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases h : e < 60
    · exact ⟨e,h,Nat.ModEq.refl _⟩
    obtain ⟨t,ht,he⟩ := ih (e-60) (by omega)
    have h1 := step.mul_right (p^(e-60))
    rw [← pow_add, ← pow_add, show 3+60+(e-60) = 3+e by omega] at h1
    exact ⟨t,ht,h1.trans he⟩

private def wheel (r p : ℕ) : Prop :=
  p^3 ∣ r ∧
  (∀ q ∈ [2,3,5,7], q ≠ p → ¬ q^3 ∣ r) ∧
  ∀ t ∈ List.range 60,
    r % 12600 = (Nat.gcd r 9261000 / p^3 * p^(3+t)) % 12600 →
    p ≠ 2 ∧ Nat.gcd r 9261000 / p^3 = r % 8

private instance (r p : ℕ) : Decidable (wheel r p) := by
  unfold wheel
  infer_instance

private theorem wheel_check : ∀ r ∈ rowClasses, ∃ p ∈ [2,3,5,7], wheel r p := by
  decide +kernel

theorem row_wheel {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    ∃ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) ∧ p^3 ∣ n ∧
      (∀ q : ℕ, q.Prime → q < 8 → q ≠ p → ¬ q^3 ∣ n) ∧
      ∀ e : ℕ, n = Nat.gcd n 9261000 / p^3 * p^(3+e) →
        p ≠ 2 ∧ Nat.gcd n 9261000 / p^3 = n % 8 := by
  obtain ⟨p,hp,hd,ho,hr⟩ := wheel_check _ (class_of_failure hij hj hbad)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  have mod_dvd (q : ℕ) (hq : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7) :
      q^3 ∣ n % 9261000 ↔ q^3 ∣ n := by
    have hm : q^3 ∣ 9261000 := by rcases hq with rfl|rfl|rfl|rfl <;> decide
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hm]
  refine ⟨p,hp,(mod_dvd p hp).mp hd,?_,?_⟩
  · intro q hq h8 hn
    have hq' : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      interval_cases q <;> first | decide | exact absurd hq (by decide)
    exact fun h => ho q (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hq') hn
      ((mod_dvd q hq').mpr h)
  · intro e he
    have hg : Nat.gcd (n % 9261000) 9261000 = Nat.gcd n 9261000 := by
      exact (Nat.gcd_rec 9261000 n).symm.trans (Nat.gcd_comm _ _)
    rw [hg] at hr
    obtain ⟨t,ht,he'⟩ := reduce_exp hp e
    have h := hr t (List.mem_range.mpr ht) (by
      rw [Nat.mod_mod_of_dvd _ (by decide : 12600 ∣ 9261000)]
      exact (congrArg (· % 12600) he).trans (he'.mul_left _))
    rwa [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 9261000)] at h

end Erdos699.Peaks.Eight
