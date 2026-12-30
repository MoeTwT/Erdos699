module

public import Erdos699.EightPascalPrimitive
public import Erdos699.EightFreeRowProducts5102

/-! # Four lossless transitions between primitive Pascal rows in placement 5102 -/

@[expose] public section
namespace Erdos699.PascalBlock
open Finset Peaks.Eight
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {n j k a : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)

include hij hj hbad

theorem loss_prime_small {p : ℕ} (hk : k < 8) (hp : p.Prime) (hpl : p ∣ loss n 8 j k) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hlt : p < 8 := by
    by_contra! h
    rcases hp.dvd_mul.mp (hpl.trans ((loss_dvd_seed hij.le hj hk).trans (seed_dvd n 8 j)))
        with hfac|hg
    · have : p = 8 := le_antisymm (hp.dvd_factorial.mp hfac) h
      subst p
      exact absurd hp (by decide)
    exact hbad ⟨p,hp,h,hg⟩
  have hs : ∀ b ∈ range 8, b.Prime → b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7 := by decide +kernel
  exact hs p (mem_range.mpr hlt) hp

include hr

theorem loss_free (hk : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7) : loss n 8 j k = 1 := by
  by_contra h
  obtain ⟨p,hp,hpl⟩ := Nat.exists_prime_and_dvd h
  have h8 : k < 8 := by omega
  have hn : 8 < n := by omega
  have hd := hpl.trans (loss_dvd hij.le hj h8)
  rcases loss_prime_small hij hj hbad h8 hp hpl with rfl|rfl|rfl|rfl
  · have h2 : n%8 = 5 := congrArg (fun q => q.a) hr
    have hs : 4 ∣ n-k := loss_prime_power hij.le hj h8 hp hpl (e := 1)
      (by rw [pow_one]; omega)
    clear * - hn h2 hk hs
    omega
  · have h3 : n%27 = 1 := congrArg (fun q => q.b) hr
    have hs : 9 ∣ n-k := loss_prime_power hij.le hj h8 hp hpl (e := 1)
      (by rw [pow_one]; omega)
    clear * - hn h3 hk hs
    omega
  · have h5 : n%125 = 0 := congrArg (fun q => q.c) hr
    clear * - hn h5 hk hd
    omega
  have h7 : n%343 = 2 := congrArg (fun q => q.d) hr
  clear * - hn h7 hk hd
  omega

theorem rowGcd_free (hk : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7) :
    rowGcd n 8 j (k+1) = rowGcd n 8 j k := by
  have h := recover_loss hij.le hj (by omega : k < 8)
  rwa [loss_free hij hj hbad hr hk, Nat.mul_one] at h

theorem prim_descend_free (hk : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7) (ha : a ≤ k) :
    prim n 8 j k a = prim n 8 j (k+1) a + prim n 8 j (k+1) (a+1) := by
  have h := prim_descend hij.le hj (by omega : k < 8) ha
  rwa [loss_free hij hj hbad hr hk, Nat.one_mul] at h

end Erdos699.PascalBlock
