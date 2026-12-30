module

public import Erdos699.EightLiftSupport
public import Erdos699.EightLiftProfile

/-! # The obligatory noncentral splits

A prime counted in the unweighted mass forces a noncentral split at
every one of its counted levels. The two high blocks determine a
divisor of the corresponding determinant at that same level.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 3000000

attribute [local instance] testLift

variable {n j p t s e k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem split_of_failure (hp : p.Prime) (h8 : 8 < p) (he : 0 < e)
    (ht : t < 8) (hn : n % p^e = t) (hs : j % p^e = s)
    (hf : ¬extra n j p t s e k) :
    ∃ d u : ℕ, 3 ≤ d ∧ d < p^k ∧ 0 < u ∧ u < d ∧ 2*u ≠ d ∧
      n % p^(e+k) = d*p^e+t ∧ j % p^(e+k) = u*p^e+s ∧
      p^(e+k) ∣ Nat.dist (d*(j-s)) (u*(n-t)) := by
  let d := n % p^(e+k) / p^e
  have dq := pow_dvd_pow p (show e ≤ e+k by omega)
  have hd : n % p^(e+k) = d*p^e+t := by
    have h := Nat.mod_add_div (n % p^(e+k)) (p^e)
    rw [Nat.mod_mod_of_dvd n dq,hn,Nat.add_comm,Nat.mul_comm] at h
    exact h.symm
  have hb : d < p^k := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mpr
    rw [Nat.mul_comm,← pow_add]
    exact Nat.mod_lt _ (pow_pos hp.pos _)
  obtain ⟨s',u,hs',hst,hu,hx,hy⟩ := block_split hij hj hbad hp h8 ht he hd
  rw [hs] at hs'
  subst s'
  have hpos : 0 < u := Nat.pos_of_ne_zero fun hz => by
    rw [hz,zero_mul] at hx
    exact hf (Or.inl (Nat.modEq_zero_iff_dvd.mp hx))
  have hlt : u < d := lt_of_le_of_ne hu fun hz => by
    rw [hz,Nat.sub_self,zero_mul] at hy
    exact hf (Or.inr (Or.inl (Nat.modEq_zero_iff_dvd.mp hy)))
  have hne : 2*u ≠ d := by
    intro h
    rw [show d-u = u by omega] at hy
    apply hf
    right; right
    have hg := central_gap hij hj hbad
    rw [line_eq hg.le ht, show n-2*j+2*s-t = n-j-(t-s)-(j-s) by omega]
    exact (hx.trans hy.symm).dvd'
  refine ⟨d,u,by omega,hb,hpos,hlt,hne,hd,?_,?_⟩
  · have hw := hx.add_right s
    rw [Nat.sub_add_cancel (by omega : s ≤ j)] at hw
    have hm : u*p^e+s < p^(e+k) :=
      (Nat.add_le_add (Nat.mul_le_mul_right _ hu) hst).trans_lt
        (hd.symm.trans_lt (Nat.mod_lt _ (pow_pos hp.pos _)))
    exact Eq.trans hw (Nat.mod_eq_of_lt hm)
  have ha := hx.add hy
  rw [show j-s+(n-j-(t-s)) = n-t by omega,← Nat.add_mul,Nat.add_sub_of_le hu] at ha
  exact (direction_iff hp.pos (le_refl k) hx ha d u).mpr (by rw [Nat.mul_comm d u])

theorem forced_split (h : p ∈ support n j)
    (hk : depth n 8 p - remainderOrder n j p < k) (hke : k ≤ depth n 8 p) :
    let q := top n 8 p
    let a := slot n p
    let b := j % q
    ∃ d u : ℕ, 3 ≤ d ∧ d < p^k ∧ 0 < u ∧ u < d ∧ 2*u ≠ d ∧
      n % p^(depth n 8 p+k) = d*q+a ∧ j % p^(depth n 8 p+k) = u*q+b ∧
      p^(depth n 8 p+k) ∣ Nat.dist (d*(j-b)) (u*(n-a)) := by
  obtain ⟨hp,h8,he,_,hw⟩ := support_cell hij hj hbad h
  apply split_of_failure hij hj hbad hp h8 he (slot_lt n p) rfl rfl
  rw [remainderOrder,reach,ite_eq_right hw.ne'] at hk
  have hl := Nat.findGreatest_le (P:=extra n j p (slot n p) (j % top n 8 p)
    (depth n 8 p)) (depth n 8 p)
  rw [Nat.sub_sub_self hl] at hk
  exact Nat.findGreatest_is_greatest hk hke

end Erdos699.Peaks.Eight.LiftDigit.Joint76
