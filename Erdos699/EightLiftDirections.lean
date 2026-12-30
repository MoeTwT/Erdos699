module

public import Erdos699.EightLiftDigit

/-! # Carry-free splitting of an arbitrary block above a row residue

Write the row residue at height e+r as d*p^e+t. The two columns
split d into u and d-u, with the lower labels s and t-s fixed at
height e. This gives a higher divisibility along the direction
u/d. For d = 2 the two extreme cases are the ordinary axes and
the middle case controls the diagonal through the same label.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit

set_option Elab.async false
set_option maxHeartbeats 2000000

variable {n j t p e r d : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))

private theorem distance_dvd {a b m : ℕ} (h : a ≡ b [MOD m]) : m ∣ Nat.dist a b := by
  rw [Nat.dist_eq_max_sub_min]
  rcases le_total a b with hle|hle
  · rw [max_eq_right hle,min_eq_left hle]
    exact h.dvd'
  rw [max_eq_left hle,min_eq_right hle]
  exact h.symm.dvd'

private theorem column_sum {a b s t : ℕ} (hs : s ≤ t) (ht : t ≤ b) (hb : b ≤ a/2) :
    b-s+(a-b-(t-s)) = a-t := by omega

include hij hj hbad

theorem block_split (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e)
    (hd : n % p^(e+r) = d*p^e+t) :
    ∃ s u : ℕ, j % p^e = s ∧ s ≤ t ∧ u ≤ d ∧
      j-s ≡ u*p^e [MOD p^(e+r)] ∧ n-j-(t-s) ≡ (d-u)*p^e [MOD p^(e+r)] := by
  have hpe := hp8.trans_le (Nat.le_self_pow he.ne' p)
  have hdiv : p^e ∣ p^(e+r) := pow_dvd_pow p (by omega)
  have hn : n % p^e = t := by
    rw [← Nat.mod_mod_of_dvd n hdiv, hd, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : t < p^e)]
  have hi : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) he
    (by rw [hn,Nat.mod_eq_of_lt hpe]; exact ht)
  have low (k : ℕ) (hk : 0 < k) : j % p^k ≤ n % p^k := by
    by_contra! h
    exact hbad ⟨p,hp,hp8.le,Nat.dvd_gcd hi
      (E699B3.dvd_choose_of_digit hp (by omega) hk h)⟩
  let s := j % p^e
  let u := j % p^(e+r) / p^e
  have hs : s ≤ t := (low e he).trans_eq hn
  have hx : j % p^(e+r) = u*p^e+s := by
    have h := Nat.mod_add_div (j % p^(e+r)) (p^e)
    rw [Nat.mod_mod_of_dvd j hdiv,Nat.add_comm,Nat.mul_comm] at h
    exact h.symm
  have hu : u ≤ d := by
    have hl := low (e+r) (by omega)
    rw [hd,hx] at hl
    by_contra! h
    have hh := Nat.mul_le_mul_right (p^e) (show d+1 ≤ u by omega)
    rw [Nat.add_mul,one_mul] at hh
    exact (Nat.not_le_of_lt (Nat.add_lt_add_left (ht.trans hpe) (d*p^e)))
      (hh.trans ((Nat.le_add_right _ s).trans hl))
  have ha : j-s ≡ u*p^e [MOD p^(e+r)] := by
    apply Nat.ModEq.add_right_cancel' s
    rw [Nat.sub_add_cancel (by omega : s ≤ j),← hx]
    exact (Nat.mod_modEq _ _).symm
  refine ⟨s,u,rfl,hs,hu,ha,?_⟩
  apply ha.add_left_cancel
  rw [column_sum hs (ht.trans hij).le hj, ← Nat.add_mul, Nat.add_sub_of_le hu]
  apply Nat.ModEq.add_right_cancel' t
  rw [Nat.sub_add_cancel (by omega : t ≤ n),← hd]
  exact (Nat.mod_modEq _ _).symm

/-- The determinant of the column pair and its prescribed direction
is divisible by the full power, even for a block of several digits. -/
theorem block_direction (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e)
    (hd : n % p^(e+r) = d*p^e+t) :
    ∃ s u : ℕ, j % p^e = s ∧ s ≤ t ∧ u ≤ d ∧
      p^(e+r) ∣ Nat.dist (d*(j-s)) (u*(n-t)) := by
  obtain ⟨s,u,hs,hle,hu,hx,hy⟩ := block_split hij hj hbad hp hp8 ht he hd
  have hn := hx.add hy
  rw [show j-s+(n-j-(t-s)) = n-t by omega, ← Nat.add_mul, Nat.add_sub_of_le hu] at hn
  refine ⟨s,u,hs,hle,hu,distance_dvd ?_⟩
  exact (hx.mul_left d).trans (by rw [Nat.mul_left_comm d u]; exact (hn.mul_left u).symm)

theorem two_directions (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e)
    (hd : n % p^(e+r) = 2*p^e+t) :
    ∃ s : ℕ, j % p^e = s ∧ s ≤ t ∧
      (p^(e+r) ∣ j-s ∨ p^(e+r) ∣ n-j-(t-s) ∨ p^(e+r) ∣ Nat.dist (2*(j-s)) (n-t)) := by
  obtain ⟨s,u,hs,hle,hu,hx,hy⟩ := block_split hij hj hbad hp hp8 ht he hd
  refine ⟨s,hs,hle,?_⟩
  interval_cases u
  · left
    rw [zero_mul] at hx
    exact Nat.modEq_zero_iff_dvd.mp hx
  · right; right
    change n-j-(t-s) ≡ 1*p^e [MOD p^(e+r)] at hy
    apply distance_dvd
    rw [two_mul,← show j-s+(n-j-(t-s)) = n-t by omega]
    exact (hx.trans hy.symm).add_left _
  right; left
  change n-j-(t-s) ≡ 0*p^e [MOD p^(e+r)] at hy
  rw [zero_mul] at hy
  exact Nat.modEq_zero_iff_dvd.mp hy

theorem two_directions_gap (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e)
    (hd : n % p^(e+r) = 2*p^e+t) (hgap : 2*j+7 ≤ n) :
    ∃ s : ℕ, j % p^e = s ∧ s ≤ t ∧
      (p^(e+r) ∣ j-s ∨ p^(e+r) ∣ n-j-(t-s) ∨ p^(e+r) ∣ n-2*j+2*s-t) := by
  obtain ⟨s,hs,hle,h⟩ := two_directions hij hj hbad hp hp8 ht he hd
  have heq : Nat.dist (2*(j-s)) (n-t) = n-2*j+2*s-t := by
    have hh : 2*(j-s) ≤ n-t := by omega
    rw [Nat.dist_eq_max_sub_min,max_eq_right hh,min_eq_left hh]
    omega
  rw [heq] at h
  exact ⟨s,hs,hle,h⟩

end Erdos699.Peaks.Eight.LiftDigit
