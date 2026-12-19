module

public import Erdos699.OmaBand
public import Erdos699.OmaDigits

/-!
# Exact slopes at indices four and five

The fixed-slope idea is due to Plasma AI, "Necessary divisibility of
the row at indices 4 and 5", in the research guide to Erdős 699.
The constants used here extend the row exclusions. The prime-power
localization follows the argument in Erdos699.Rational.
-/

@[expose] public section
namespace Erdos699.Row
open Finset

private theorem large_power {n i j t a q p e : ℕ} (hij : i < j) (hj : j ≤ n / 2)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (hp : p.Prime) (hpi : i ≤ p) (hd : p ^ e ∣ n - t) (he : i < p ^ e) :
    p ^ e ∣ ∏ s ∈ range (t + 1), Nat.dist (q * (j - s)) (a * (n - t)) := by
  by_cases he0 : e = 0
  · simp [he0]
  have hn : n % p ^ e = t :=
    Eq.trans ((Nat.modEq_iff_dvd' (by omega : t ≤ n)).mpr hd).symm
      (Nat.mod_eq_of_lt (by omega))
  have hdiv : p ∣ n.choose i := by
    apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
    rwa [hn, Nat.mod_eq_of_lt he]
  let s := j % p ^ e
  have hs : s ≤ t := by
    by_contra! h
    apply hbad ⟨p, hp, hpi, Nat.dvd_gcd hdiv ?_⟩
    apply E699B3.dvd_choose_of_digit (e := e) hp (by omega) (by omega)
    rwa [hn]
  have hx : p ^ e ∣ q * (j - s) := (Nat.dvd_sub_mod j).mul_left _
  have hy : p ^ e ∣ a * (n - t) := hd.mul_left _
  refine dvd_trans ?_ (dvd_prod_of_mem
    (fun s => Nat.dist (q * (j - s)) (a * (n - t))) (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rcases le_total (q * (j - s)) (a * (n - t)) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact Nat.dvd_sub hy hx
  · rw [Nat.dist_eq_sub_of_le_right h]
    exact Nat.dvd_sub hx hy


def extra (i : ℕ) : ℕ := if i = 5 then 5 else 1

def scale (i e f s : ℕ) : ℕ :=
  extra i * (if 2 ∣ s then 2^e else 1) * (if 3 ∣ s then 3^f else 1)

theorem extra_pos (i : ℕ) : 0 < extra i := by unfold extra; split <;> decide

theorem scale_pos (i e f s : ℕ) : 0 < scale i e f s := by
  unfold scale
  have := extra_pos i
  split <;> split <;> positivity

def allowed (x i B : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → p^k ∣ x → (p < i ∨ p^k ≤ i) → p^k ∣ B

theorem usable {x i e f : ℕ} (hi : i = 4 ∨ i = 5)
    (he : ¬2^(e+1) ∣ x) (hf : ¬3^(f+1) ∣ x) : allowed x i (scale i e f (x%6)) := by
  intro p k hp hd hs
  by_cases hk : k = 0
  · simp [hk]
  have hk' := Nat.le_self_pow hk p
  have hp' := hp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have hpx : p ∣ x := (dvd_pow_self p hk).trans hd
  unfold scale
  rcases (show p = 2 ∨ p = 3 ∨ p = 5 by omega) with rfl | rfl | rfl
  · have h2 : 2 ∣ x%6 := by omega
    have hl : k ≤ e := le_of_not_gt (fun h => he ((pow_dvd_pow _ h).trans hd))
    rw [ite_eq_left h2]
    exact ((pow_dvd_pow _ hl).mul_left _).mul_right _
  · have h3 : 3 ∣ x%6 := by omega
    have hl : k ≤ f := le_of_not_gt (fun h => hf ((pow_dvd_pow _ h).trans hd))
    rw [ite_eq_left h3]
    exact (pow_dvd_pow _ hl).mul_left _
  · have hi' : i = 5 := by omega
    have hk5 : 5^k = 5 := by omega
    rw [hk5, hi']
    exact (show 5 ∣ extra 5 by decide).mul_right _ |>.mul_right _

private theorem support {n i j t a q B : ℕ} (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (hs : allowed (n-t) i B) (hB : 0 < B) :
    n-t ∣ B * ∏ s ∈ range (t+1), Nat.dist (q*(j-s)) (a*(n-t)) := by
  by_cases hh : (∏ s ∈ range (t+1), Nat.dist (q*(j-s)) (a*(n-t))) = 0
  · rw [hh,mul_zero]; exact dvd_zero _
  have hpos := Nat.mul_pos hB (Nat.pos_of_ne_zero hh)
  have hnt : 0 < n-t := by omega
  apply (Nat.factorization_prime_le_iff_dvd hnt.ne' hpos.ne').mp
  intro p hp
  let d := (n-t).factorization p
  have hd : p^d ∣ n-t := Nat.ordProj_dvd _ _
  apply (hp.pow_dvd_iff_le_factorization hpos.ne').mp
  by_cases h : p < i ∨ p^d ≤ i
  · exact (hs p d hp hd h).mul_right _
  exact (large_power (a:=a) (q:=q) hij hj hbad ht hp (by omega) hd (by omega)).mul_left _

theorem slope {n i j e f : ℕ} (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (he : ¬2^(e+1) ∣ n) (hf : ¬3^(f+1) ∣ n) :
    ∃ a : ℕ, 0 < a ∧ a ≤ scale i e f (n%6)/2 ∧ scale i e f (n%6)*j = a*n := by
  let q := scale i e f (n%6)
  have hq : 0 < q := scale_pos _ _ _ _
  have hd : n ∣ q*j := by
    simpa [q, Nat.dist_eq_max_sub_min] using support (a:=0) (q:=1) (t:=0) hij hj hbad (by omega) (usable hi he hf) hq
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

def constant (i a q t : ℕ) := extra i * ∏ s ∈ range (t+1), Nat.dist (a*t) (q*s)

theorem fixed {n i j t a q : ℕ} (hi : i = 4 ∨ i = 5) (hij : i < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (ht : t < i) (hs : ¬2 ∣ n-t ∧ ¬3 ∣ n-t) (he : q*j = a*n) :
    n-t ∣ constant i a q t := by
  have hu : allowed (n-t) i (extra i) := by
    simpa [scale] using usable (x:=n-t) (e:=0) (f:=0) hi hs.1 hs.2
  have h := support (q:=q) (a:=a) hij hj hbad ht hu (extra_pos _)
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

end Erdos699.Row
