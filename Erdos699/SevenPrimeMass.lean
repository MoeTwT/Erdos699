module

public import Erdos699.SevenFloorRatio
public import Mathlib.NumberTheory.Chebyshev

/-!
# Common divisors from prime powers in the two adjacent Padé forms

The mass of a weight on prime powers is its sum with weight log p. We
compare the double-carry weight to factorials and least common multiples.
-/

@[expose] public section
namespace Erdos699.Seven.Analytic
open Finset Pade

noncomputable def mass (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ N.primesLE, (∑ i ∈ Ico 1 (N+2), f (p^i)) * Real.log p

def pack (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∏ p ∈ N.primesLE, p ^ (∑ i ∈ Ico 1 (N+2), f (p^i))

theorem pack_pos (N : ℕ) (f : ℕ → ℕ) : 0 < pack N f :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem val_pack {p : ℕ} (N : ℕ) (f : ℕ → ℕ) (hp : p.Prime) :
    (pack N f).factorization p =
      if p ≤ N then ∑ i ∈ Ico 1 (N+2), f (p^i) else 0 := by
  rw [pack, Nat.factorization_prod_apply (fun _ hh =>
    (pow_pos (Nat.prime_of_mem_primesLE hh).pos _).ne')]
  have h : ∀ q ∈ N.primesLE,
      (q ^ (∑ i ∈ Ico 1 (N+2), f (q^i))).factorization p =
        if q = p then ∑ i ∈ Ico 1 (N+2), f (q^i) else 0 := by
    intro q hq
    simp only [(Nat.prime_of_mem_primesLE hq).factorization_pow, Finsupp.single_apply, eq_comm (a:=p) (b:=q)]
  rw [sum_congr rfl h, sum_ite_eq']
  simp [Nat.mem_primesLE, hp]

theorem log_pack (N : ℕ) (f : ℕ → ℕ) :
    Real.log (pack N f) = mass N (fun q => (f q : ℝ)) := by
  rw [pack, Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (pow_pos (Nat.prime_of_mem_primesLE hp).pos _).ne')]
  simp only [mass, Nat.cast_pow, Real.log_pow, Nat.cast_sum]

theorem mass_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ q, 1 < q → f q ≤ g q) :
    mass N f ≤ mass N g := by
  apply sum_le_sum
  intro p hp
  have h1 := (Nat.prime_of_mem_primesLE hp).one_lt
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast h1.le))
  apply sum_le_sum
  intro i hi
  exact h _ (one_lt_pow₀ h1 (by have := (mem_Ico.mp hi).1; omega))

theorem mass_add (N : ℕ) (f g : ℕ → ℝ) :
    mass N (fun q => f q + g q) = mass N f + mass N g := by
  simp only [mass, sum_add_distrib, add_mul]

theorem mass_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mass N (fun q => c * f q) = c * mass N f := by
  simp only [mass, ← mul_sum, mul_assoc]

theorem mass_zero (N : ℕ) : mass N (fun _ => 0) = 0 := by simp [mass]

private theorem pack_eq {N a : ℕ} {f : ℕ → ℕ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → a.factorization p =
      if p ≤ N then ∑ i ∈ Ico 1 (N+2), f (p^i) else 0) : pack N f = a := by
  apply Nat.factorization_inj (pack_pos _ _).ne' ha
  ext p
  by_cases hp : p.Prime
  · exact (val_pack N f hp).trans (h p hp).symm
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

theorem mass_fact {N v : ℕ} (hv : v ≤ N) :
    mass N (fun q => ((v / q : ℕ) : ℝ)) = Real.log (v.factorial : ℝ) := by
  rw [← log_pack]
  congr 2
  apply pack_eq (Nat.factorial_ne_zero _)
  intro p hp
  split
  · exact Nat.factorization_factorial hp (by have := Nat.log_le_self p v; omega)
  · exact Nat.factorization_eq_zero_of_not_dvd (by rw [hp.dvd_factorial]; omega)

theorem mass_cut {N v : ℕ} (hv : v ≤ N) :
    mass N (fun q => if q ≤ v then 1 else 0) = Real.log (Nat.lcmUpto v : ℝ) := by
  have eq : pack N (fun q => if q ≤ v then 1 else 0) = Nat.lcmUpto v := by
    apply pack_eq (Nat.lcmUpto_ne_zero _)
    intro p hp
    rw [Nat.factorization_lcmUpto _ hp]
    split
    · by_cases h : v = 0
      · subst v
        simp [show ∀ i : ℕ, ¬p^i ≤ 0 from fun i => not_le.mpr (pow_pos hp.pos _)]
      have hh : (Ico 1 (N+2)).filter (fun i => p^i ≤ v) = Icc 1 (Nat.log p v) := by
        ext i
        rw [mem_filter, mem_Ico, mem_Icc, ← Nat.le_log_iff_pow_le hp.one_lt h]
        have := Nat.log_le_self p v
        omega
      rw [← sum_filter, hh, sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    · exact Nat.log_of_lt (by omega)
  rw [← eq, log_pack]
  simp

def doubleCarry (x y z q : ℕ) : ℕ :=
  if x/q + y/q + z/q + 2 ≤ (x+y+z)/q then 1 else 0

private theorem carry {x y z q i j s m : ℕ} (hq : 1 < q) (hs : s ≤ 1)
    (hk : (i+j = y+s ∧ m = z) ∨ (i+j = z ∧ m = y+s)) :
    doubleCarry x y z q ≤ (if q ≤ 1%q + y%q then 1 else 0) +
      ((if q ≤ i%q + x%q then 1 else 0) + (if q ≤ j%q + m%q then 1 else 0)) := by
  rw [doubleCarry]
  split
  case isFalse => exact Nat.zero_le _
  next h =>
    have hsum : 2*q ≤ x%q + y%q + z%q := by
      have hi := (Nat.mul_le_mul_left q h).trans (Nat.mul_div_le _ _)
      rw [mul_add, mul_add, mul_add] at hi
      have := Nat.mod_add_div x q
      have := Nat.mod_add_div y q
      have := Nat.mod_add_div z q
      omega
    rw [Nat.mod_eq_of_lt hq]
    by_cases hk' : q ≤ 1 + y%q
    · rw [ite_eq_left hk']; omega
    have hr : y%q ≤ (y+s)%q := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : s < q),
        Nat.mod_eq_of_lt (by omega : y%q+s < q)]
      omega
    have hr' : (i+j)%q ≤ i%q + j%q := by
      rw [Nat.add_mod]
      exact Nat.mod_le _ _
    rcases hk with ⟨he,rfl⟩|⟨he,rfl⟩ <;> rw [he] at hr' <;> split_ifs <;> omega

theorem coefficient_dvd {x y z i j s m : ℕ} (hs : s ≤ 1)
    (hk : (i+j = y+s ∧ m = z) ∨ (i+j = z ∧ m = y+s)) :
    pack (x+y+z) (doubleCarry x y z) ∣ (y+1) *
      ((x+1).multichoose i * (m+1).multichoose j) := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show x+1+i-1 = i+x by omega,
    show m+1+j-1 = j+m by omega, ← Nat.choose_one_right (y+1)]
  have hb := Nat.choose_pos (by omega : 1 ≤ y+1)
  have hi := Nat.choose_pos (by omega : i ≤ i+x)
  have hj := Nat.choose_pos (by omega : j ≤ j+m)
  apply (Nat.factorization_prime_le_iff_dvd (pack_pos _ _).ne'
    (mul_ne_zero hb.ne' (mul_ne_zero hi.ne' hj.ne'))).mp
  intro p hp
  have hlog {k : ℕ} (h : k ≤ x+y+z+1) : Nat.log p k < x+y+z+2 :=
    (Nat.log_le_self _ _).trans_lt (by omega)
  rw [val_pack _ _ hp]
  split
  case isFalse => exact Nat.zero_le _
  rw [Nat.factorization_mul hb.ne' (mul_ne_zero hi.ne' hj.ne'),
    Nat.factorization_mul hi.ne' hj.ne']
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [Nat.factorization_choose hp (by omega : 1 ≤ y+1) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : i ≤ i+x) (hlog (by omega)),
    Nat.factorization_choose hp (by omega : j ≤ j+m) (hlog (by omega))]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  exact carry (one_lt_pow₀ hp.one_lt (by have := (mem_Ico.mp hd).1; omega)) hs hk

theorem form_dvd {x y z k s m : ℕ} (hs : s ≤ 1)
    (hk : (k = y+s ∧ m = z) ∨ (k = z ∧ m = y+s)) (X Y : ℤ) :
    (pack (x+y+z) (doubleCarry x y z) : ℤ) ∣
      ((y+1 : ℕ) : ℤ) * R (k+1) (x+1) (m+1) X Y := by
  rw [R, Finset.mul_sum]
  apply dvd_sum
  intro w hw
  rw [← mul_assoc, ← mul_assoc]
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  exact_mod_cast coefficient_dvd (i:=w.1) (j:=w.2) hs (by rw [mem_antidiagonal.mp hw]; exact hk)

end Erdos699.Seven.Analytic
