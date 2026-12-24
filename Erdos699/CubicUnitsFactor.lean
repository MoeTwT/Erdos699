module

public import Erdos699.CubicUnitsDescent

/-!
# A finite-image factorization of every norm-one element

The descent uses inverses. Modulo any positive integer, an inverse of a
unit is congruent to a nonnegative power, by the pigeonhole principle.
-/

@[expose] public section
namespace Erdos699I3.Hessian.Units

variable {s : Bool} {L : ℕ}

private theorem inverse_power_aux {a i : T} (hi : mul s a i = one)
    {m n : ℕ} (hmn : m < n) (h : Cong L (pow s a m) (pow s a n)) :
    ∃ k : ℕ, Cong L i (pow s a k) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := h.mul (s := s) (Cong.refl L i)
    rw [pow_zero,one_mul,pow_succ,mul_assoc,hi,mul_one] at hh
    exact ⟨k,hh⟩
  | succ m ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hh := h.mul (s := s) (Cong.refl L i)
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc,hi,mul_one,mul_one] at hh
    exact ih (by omega : m < k) hh

private theorem inverse_power (hL : 0 < L) {a i : T} (hi : mul s a i = one) :
    ∃ k : ℕ, Cong L i (pow s a k) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let red (q : T) : ZMod L × ZMod L × ZMod L := (q.1,q.2.1,q.2.2)
  obtain ⟨m,n,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => red (pow s a k))
  have h : Cong L (pow s a m) (pow s a n) := by
    simpa only [red,Prod.mk.injEq,ZMod.intCast_eq_intCast_iff,Cong] using he
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact inverse_power_aux hi hh h
  · exact inverse_power_aux hi hh h.symm

private def Gen (s : Bool) (L : ℕ) (q : T) : Prop :=
  ∃ b c : ℕ, Cong L q (mul s (pow s (u s) b) (pow s (v s) c))

private theorem exchange (s : Bool) (a b c d : T) :
    mul s (mul s a b) (mul s c d) = mul s (mul s a c) (mul s b d) := by
  rw [mul_assoc,mul_assoc,← mul_assoc s b c d,mul_comm s b c,mul_assoc]

private theorem Gen.mul {p q : T} (hp : Gen s L p) (hq : Gen s L q) :
    Gen s L (mul s p q) := by
  obtain ⟨i,j,hi⟩ := hp
  obtain ⟨k,l,hk⟩ := hq
  refine ⟨i+k,j+l,?_⟩
  rw [pow_add,pow_add,exchange]
  exact hi.mul hk

private theorem gen_u {q : T} {n : ℕ} (h : Cong L q (pow s (u s) n)) : Gen s L q :=
  ⟨n,0,by rw [pow_zero,mul_one]; exact h⟩

private theorem gen_v {q : T} {n : ℕ} (h : Cong L q (pow s (v s) n)) : Gen s L q :=
  ⟨0,n,by rw [pow_zero,one_mul]; exact h⟩

/-- Every unit of norm one is represented by nonnegative powers of the
two displayed generators modulo any positive modulus. -/
theorem unit_factor (s : Bool) (L : ℕ) (hL : 0 < L) (q : T) (hn : norm s q = 1) :
    ∃ b c : ℕ, Cong L q (mul s (pow s (u s) b) (pow s (v s) c)) := by
  have hu : Gen s L (u s) := gen_u (n := 1) (by rw [pow_succ,pow_zero,one_mul])
  have hv : Gen s L (v s) := gen_v (n := 1) (by rw [pow_succ,pow_zero,one_mul])
  obtain ⟨_,hu'⟩ := inverse_power hL (mul_iu s)
  obtain ⟨_,hv'⟩ := inverse_power hL (mul_iv s)
  have hiu := gen_u hu'
  have hiv := gen_v hv'
  suffices hh : ∀ k : ℕ, ∀ p, norm s p = 1 → height s p < (k:ℤ) → Gen s L p by
    exact hh ((height s q).toNat+1) q hn (by omega)
  intro k
  induction k with
  | zero =>
    intro p _ hp
    have := height_nonneg s p
    omega
  | succ k ih =>
    intro p hp hk
    have back (w r : T) (hwr : mul s r w = one) (hw : norm s w = 1)
        (hr : Gen s L r) (hl : height s (mul s w p) < height s p) : Gen s L p := by
      have hstep := ih (mul s w p) (by rw [norm_mul,hw,hp]; decide) (by omega)
      have h := hr.mul hstep
      rwa [← mul_assoc,hwr,one_mul] at h
    rcases reduce_unit hp with rfl|h|h|h|h
    · exact gen_u (s := s) (n := 0) (by rfl)
    · exact back _ _ (mul_iv s) (by cases s <;> decide) hv h
    · exact back _ _ (mul_iu s) (by cases s <;> decide) hu h
    · exact back _ _ (by cases s <;> decide) (by cases s <;> decide) (hiu.mul hiv) h
    · exact back _ _ (by cases s <;> decide) (by cases s <;> decide) hiu h

end Erdos699I3.Hessian.Units
