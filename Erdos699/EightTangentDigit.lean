module

public import Erdos699.EightTangentStrong
public import Erdos699.EightLiftDirections

/-! # A direction supplied by a block of high row digits

Take the longest block of length at most e whose value is at most 1024.
At every positive length its value is a unit at p by maximality of e.
Absence of carries bounds the column block by the row block.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Pencil
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2300000

def rowDigit (n p k : ℕ) := n % p^(depth n 8 p+k) / top n 8 p

def credit (n p : ℕ) := Nat.findGreatest (fun k => rowDigit n p k ≤ 1024) (depth n 8 p)

theorem credit_le (n p : ℕ) : credit n p ≤ depth n 8 p := Nat.findGreatest_le _

theorem digit_eq (n p k : ℕ) :
    n % p^(depth n 8 p+k) = rowDigit n p k * top n 8 p + slot n p := by
  have h := Nat.mod_add_div (n % p^(depth n 8 p+k)) (top n 8 p)
  have hd : top n 8 p ∣ p^(depth n 8 p+k) := pow_dvd_pow _ (Nat.le_add_right _ _)
  rw [Nat.mod_mod_of_dvd n hd,Nat.add_comm,Nat.mul_comm] at h
  exact h.symm

theorem digit_unit {n p k : ℕ} (hn : 8 < n) (hp : p.Prime) (hk : 0 < k) :
    ¬p ∣ rowDigit n p k := by
  intro hd
  have ht := slot_lt n p
  have hsub : n-slot n p ≡ rowDigit n p k * top n 8 p [MOD p^(depth n 8 p+k)] := by
    apply Nat.ModEq.add_right_cancel' (slot n p)
    rw [Nat.sub_add_cancel (by omega : slot n p ≤ n),← digit_eq]
    exact (Nat.mod_modEq _ _).symm
  have hl : p^(depth n 8 p+1) ∣ n-slot n p := by
    apply (hsub.dvd_iff (pow_dvd_pow p (by omega : depth n 8 p+1 ≤ depth n 8 p+k))).mpr
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_dvd_mul hd (dvd_refl _)
  have hx := (hp.pow_dvd_iff_le_factorization (by omega : n-slot n p ≠ 0)).mp hl
  have hy : (n-slot n p).factorization p ≤ depth n 8 p :=
    le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr ht)
  omega

def relevant (n : ℕ) := (n.choose 8).primeFactors.filter fun p => 8 < p

def pays (n j p : ℕ) (v : Dir) : Prop :=
  credit n p = 0 ∨ Nat.Coprime v.1 (top n 8 p) ∧
    p^(depth n 8 p+credit n p) ∣
      Nat.dist (v.1*(j-j%top n 8 p)) (v.2*(n-slot n p))

theorem block_payment {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (p : ℕ) : ∃ v : Dir, small v ∧ (p ∈ relevant n → pays n j p v) := by
  by_cases hc : p ∈ relevant n ∧ 0 < credit n p
  · obtain ⟨hm,hk⟩ := hc
    obtain ⟨hp',h8⟩ := mem_filter.mp hm
    have hp := Nat.prime_of_mem_primeFactors hp'
    have he := hk.trans_le (credit_le n p)
    have hu := digit_unit (by omega : 8 < n) hp hk
    have hd : 0 < rowDigit n p (credit n p) := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hu (hz ▸ dvd_zero p)
    have hb : rowDigit n p (credit n p) ≤ 1024 := by
      obtain ⟨k,_,hle,hmk⟩ := Nat.findGreatest_pos.mp hk
      exact Nat.findGreatest_spec (P:=fun r => rowDigit n p r ≤ 1024) hle hmk
    obtain ⟨s,u,rfl,_,hle,hdiv⟩ := LiftDigit.block_direction hij hj hbad hp h8
      (slot_lt n p) he (digit_eq n p (credit n p))
    exact ⟨(rowDigit n p (credit n p),u),⟨hd,hb,hle.trans hb⟩,
      fun _ => Or.inr ⟨((hp.coprime_iff_not_dvd.mpr hu).pow_left _).symm,hdiv⟩⟩
  refine ⟨(1,0),by unfold small; decide,fun hp => Or.inl ?_⟩
  exact Nat.eq_zero_of_not_pos fun h => hc ⟨hp,h⟩

end Erdos699.Peaks.Eight.Quint.Pencil
