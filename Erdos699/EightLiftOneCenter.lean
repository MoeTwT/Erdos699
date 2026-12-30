module

public import Erdos699.EightLiftTwoCenter

/-! # Central lift at digit one for every row meeting the middle cut -/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open Aligned PascalBlock Finset

set_option Elab.async false
set_option maxHeartbeats 1800000

theorem one_center {n j p t e r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8) (he : 0 < e) (hr : 0 < r)
    (hd : n % p^(e+r) = p^e+t) (hs : j % p^e < 4) (hu : t-j%p^e < 4) :
    p^r ∣ rest8 n j 4 := by
  have hd' : n % p^(e+r) = 1*p^e+t := by rw [one_mul,hd]
  obtain ⟨s,u,rfl,hle,hb,hx,hy⟩ := block_split hij hj hbad hp hp8 ht he hd'
  interval_cases u
  · rw [zero_mul] at hx
    have h' := block_excess hij (by omega) hp hp8 ht he hr hd' hp.not_dvd_one hle
      (Nat.modEq_zero_iff_dvd.mp hx)
    exact dvd_mul_of_dvd_left (h'.trans
      (dvd_prod_of_mem (fun a => (j-a)/part n j a) (mem_range.mpr hs))) _
  change n-j-(t-j%p^e) ≡ 0*p^e [MOD p^(e+r)] at hy
  rw [zero_mul] at hy
  have h' := block_excess (by omega : 8 < n-j) (Nat.sub_le _ _) hp hp8 ht he hr hd'
    hp.not_dvd_one (Nat.sub_le _ _) (Nat.modEq_zero_iff_dvd.mp hy)
  exact dvd_mul_of_dvd_right (h'.trans
    (dvd_prod_of_mem (fun a => (n-j-a)/part n (n-j) a) (mem_range.mpr hu))) _

end Erdos699.Peaks.Eight.LiftDigit
