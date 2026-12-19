module

public import Erdos699.RowPairs

/-!
# Slopes for the primes 2, 3 and 5

In columns six and seven, the small prime factors live on these three
bases. Work modulo 30 so that a single shift avoids all of them.
A factor 7 is retained in the prime-index case.
-/

@[expose] public section
namespace Erdos699.Row.Six
open Finset

def base (i : ℕ) : ℕ := if i = 7 then 7 else 1

def denom (i e f g s : ℕ) : ℕ :=
  base i * (if 2 ∣ s then 2^e else 1) * (if 3 ∣ s then 3^f else 1) *
    (if 5 ∣ s then 5^g else 1)

theorem base_pos (i : ℕ) : 0 < base i := by unfold base; split <;> decide

theorem denom_pos (i e f g s : ℕ) : 0 < denom i e f g s := by
  unfold denom
  have := base_pos i
  split <;> split <;> split <;> positivity

theorem usable {x i e f g : ℕ} (hi : i = 6 ∨ i = 7)
    (he : ¬2^(e+1) ∣ x) (hf : ¬3^(f+1) ∣ x) (hg : ¬5^(g+1) ∣ x) :
    allowed x i (denom i e f g (x%30)) := by
  intro p k hp hd hs
  by_cases hk : k = 0
  · simp [hk]
  have hk' := Nat.le_self_pow hk p
  have hp' := hp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have hp6 : p ≠ 6 := by rintro rfl; exact (by decide : ¬Nat.Prime 6) hp
  have hpx : p ∣ x := (dvd_pow_self p hk).trans hd
  unfold denom
  rcases (show p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 by omega) with rfl | rfl | rfl | rfl
  · have h2 : 2 ∣ x%30 := by omega
    have hl : k ≤ e := le_of_not_gt (fun h => he ((pow_dvd_pow _ h).trans hd))
    rw [ite_eq_left h2]
    exact (((pow_dvd_pow _ hl).mul_left _).mul_right _).mul_right _
  · have h3 : 3 ∣ x%30 := by omega
    have hl : k ≤ f := le_of_not_gt (fun h => hf ((pow_dvd_pow _ h).trans hd))
    rw [ite_eq_left h3]
    exact ((pow_dvd_pow _ hl).mul_left _).mul_right _
  · have h5 : 5 ∣ x%30 := by omega
    have hl : k ≤ g := le_of_not_gt (fun h => hg ((pow_dvd_pow _ h).trans hd))
    rw [ite_eq_left h5]
    exact (pow_dvd_pow _ hl).mul_left _
  · have hi' : i = 7 := by omega
    have hk7 : 7^k = 7 := by omega
    rw [hk7, hi']
    exact (((show 7 ∣ base 7 by decide).mul_right _).mul_right _).mul_right _

theorem slope {n i j e f g : ℕ} (hi : i = 6 ∨ i = 7) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (he : ¬2^(e+1) ∣ n) (hf : ¬3^(f+1) ∣ n) (hg : ¬5^(g+1) ∣ n) :
    ∃ a : ℕ, 0 < a ∧ a ≤ denom i e f g (n%30)/2 ∧ denom i e f g (n%30)*j = a*n := by
  let q := denom i e f g (n%30)
  have hq : 0 < q := denom_pos _ _ _ _ _
  have hd : n ∣ q*j := by
    simpa [q, Nat.dist_eq_max_sub_min] using
      support (a:=0) (q:=1) (t:=0) hij hj hbad (by omega) (usable hi he hf hg) hq
  obtain ⟨a,ha⟩ := hd
  rw [Nat.mul_comm n a] at ha
  refine ⟨a,?_,?_,ha⟩
  · exact Nat.pos_of_mul_pos_right (ha ▸ Nat.mul_pos hq (by omega : 0 < j) : 0 < a*n)
  · have h : (2*a)*n ≤ q*n := by
      rw [mul_assoc, ← ha, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    have := Nat.le_of_mul_le_mul_right h (by omega : 0 < n)
    change a ≤ q/2
    omega

def constant (i a q t : ℕ) := base i * ∏ s ∈ range (t+1), Nat.dist (a*t) (q*s)

theorem fixed {n i j t a q : ℕ} (hi : i = 6 ∨ i = 7) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (hs : ¬2 ∣ n-t ∧ ¬3 ∣ n-t ∧ ¬5 ∣ n-t) (he : q*j = a*n) :
    n-t ∣ constant i a q t := by
  have hu : allowed (n-t) i (base i) := by
    simpa [denom] using usable (x:=n-t) (e:=0) (f:=0) (g:=0) hi hs.1 hs.2.1 hs.2.2
  have h := support (q:=q) (a:=a) hij hj hbad ht hu (base_pos _)
  have hw (s : ℕ) (hs : s ∈ range (t+1)) :
      Nat.dist (q*(j-s)) (a*(n-t)) = Nat.dist (a*t) (q*s) := by
    have hs' := mem_range.mp hs
    have hq := Nat.mul_le_mul_left q (show s ≤ j by omega)
    have ha := Nat.mul_le_mul_left a (show t ≤ n by omega)
    rw [Nat.mul_sub, Nat.mul_sub, Nat.dist_eq_max_sub_min, Nat.dist_eq_max_sub_min]
    omega
  unfold constant
  rw [prod_congr rfl hw] at h
  exact h

end Erdos699.Row.Six
