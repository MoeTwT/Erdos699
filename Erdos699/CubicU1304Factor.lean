module

public import Erdos699.CubicU1304Descent

/-!
# A finite-image factorization of every norm-one element

The descent uses inverses. Modulo any positive integer, an inverse of a
unit is congruent to a nonnegative power, by the pigeonhole principle.
-/

@[expose] public section
namespace Erdos699I3.Hessian.U1304

variable {L : ℕ}

private theorem inverse_power_aux {a i : T} (hi : mul a i = one)
    {m n : ℕ} (hmn : m < n) (h : Cong L (pow a m) (pow a n)) :
    ∃ k : ℕ, Cong L i (pow a k) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := h.mul (Cong.refl L i)
    rw [pow_zero,one_mul,pow_succ,mul_assoc,hi,mul_one] at hh
    exact ⟨k,hh⟩
  | succ m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := h.mul (Cong.refl L i)
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc,hi,mul_one,mul_one] at hh
    exact ih (by omega : m < k) hh

private theorem inverse_power (hL : 0 < L) {a i : T} (hi : mul a i = one) :
    ∃ k : ℕ, Cong L i (pow a k) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let red (q : T) : ZMod L × ZMod L × ZMod L := (q.1,q.2.1,q.2.2)
  obtain ⟨m,n,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => red (pow a k))
  have h : Cong L (pow a m) (pow a n) := by
    simpa only [red,Prod.mk.injEq,ZMod.intCast_eq_intCast_iff,Cong] using he
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact inverse_power_aux hi hh h
  · exact inverse_power_aux hi hh h.symm

private def Gen (L : ℕ) (q : T) : Prop :=
  ∃ b c : ℕ, Cong L q (mul (pow u b) (pow v c))

private theorem exchange (a b c d : T) :
    mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  rw [mul_assoc,mul_assoc,← mul_assoc b c d,mul_comm b c,mul_assoc]

private theorem Gen.mul {p q : T} (hp : Gen L p) (hq : Gen L q) :
    Gen L (mul p q) := by
  obtain ⟨i,j,hi⟩ := hp
  obtain ⟨k,l,hk⟩ := hq
  refine ⟨i+k,j+l,?_⟩
  rw [pow_add,pow_add,exchange]
  exact hi.mul hk

private theorem gen_u {q : T} {n : ℕ} (h : Cong L q (pow u n)) : Gen L q :=
  ⟨n,0,by rw [pow_zero,mul_one]; exact h⟩

private theorem gen_v {q : T} {n : ℕ} (h : Cong L q (pow v n)) : Gen L q :=
  ⟨0,n,by rw [pow_zero,one_mul]; exact h⟩

/-- Every unit of norm one is represented by nonnegative powers of the
two displayed generators modulo any positive modulus. -/
theorem unit_factor (L : ℕ) (hL : 0 < L) (q : T) (hn : norm q = 1) :
    ∃ b c : ℕ, Cong L q (mul (pow u b) (pow v c)) := by
  have hu : Gen L u := gen_u (n := 1) (by rw [pow_succ,pow_zero,one_mul])
  have hv : Gen L v := gen_v (n := 1) (by rw [pow_succ,pow_zero,one_mul])
  obtain ⟨_,hv'⟩ := inverse_power hL mul_iv
  have hiv := gen_v hv'
  obtain ⟨_,hu'⟩ := inverse_power hL mul_iu
  have hiu := gen_u hu'
  suffices hh : ∀ k : ℕ, ∀ p, norm p = 1 → height p < (k:ℤ) → Gen L p by
    exact hh ((height q).toNat+1) q hn (by omega)
  intro k
  induction k with
  | zero =>
    intro p _ hp
    have := height_nonneg p
    omega
  | succ k ih =>
    intro p hp hk
    have back (w r : T) (hwr : mul r w = one) (hw : norm w = 1)
        (hr : Gen L r) (hl : height (mul w p) < height p) : Gen L p := by
      have hstep := ih (mul w p) (by rw [norm_mul,hw,hp]; decide) (by omega)
      have h := hr.mul hstep
      rwa [← mul_assoc,hwr,one_mul] at h
    rcases reduce_unit hp with rfl|h|h|h|h
    · exact gen_u (n := 0) (by rfl)
    · exact back _ _ (by decide) (by decide) (hiu.mul hv) h
    · exact back _ _ (by decide) (by decide) hu h
    · exact back _ _ (by decide) (by decide) hiv h
    · exact back _ _ (by decide) (by decide) hiu h

end Erdos699I3.Hessian.U1304
