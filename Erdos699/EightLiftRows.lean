module

public import Erdos699.EightLiftTable

/-! # Testing higher blocks on the row alone

The row weights dominate all possible choices of the column label.
The split of a block equal to one or two always contributes in one
of the three directions. We credit the longest such block at each prime.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.LiftDigit.Joint76
open Finset Slots Residual
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

def cap (t : ℕ) := [5,6,5,6,5,6,5,0].getD t 0

theorem need_le_cap :
    ∀ t ∈ range 8, ∀ s ∈ range (t+1), need t s ≤ cap t := by
  decide +kernel

def smallBlock (n p t e r : ℕ) : Prop :=
  n % p^(e+r) = p^e+t ∨ n % p^(e+r) = 2*p^e+t

local instance smallDec (n p t e r : ℕ) : Decidable (smallBlock n p t e r) := by
  unfold smallBlock
  infer_instance

def lengthAt (n p : ℕ) :=
  Nat.findGreatest (smallBlock n p (slot n p) (depth n 8 p)) (depth n 8 p)

def rowTerm (n p : ℕ) :=
  (p^(depth n 8 p - lengthAt n p))^cap (slot n p)

def rowLoss (n : ℕ) :=
  ∏ p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p), rowTerm n p

theorem rowLoss_pos (n : ℕ) : 0 < rowLoss n := by
  apply prod_pos
  intro p hp
  exact pow_pos (pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _) _

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem row_funded : funded n j (rowLoss n) left right slope := by
  intro p t hp hp8 ht hd he s
  obtain ⟨hn,hs,hc⟩ := label_of_top hij hj hbad hp hp8 ht hd he
  have hm : p ∈ (n.choose 8).primeFactors.filter (fun p => 8 < p) :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hc,Nat.choose_ne_zero (by omega)⟩,hp8⟩
  have hk : need t s ≤ cap t :=
    need_le_cap t (mem_range.mpr ht) s (mem_range.mpr (Nat.lt_succ_of_le hs))
  have ht' : slot n p = t := hn
  refine ⟨lengthAt n p, Nat.findGreatest_le _,?_,?_⟩
  · rcases Nat.eq_zero_or_pos (lengthAt n p) with h|h
    · rw [h]
      exact Or.inl (Nat.dvd_sub_mod _)
    obtain ⟨r,_,hr,hdigit⟩ := Nat.findGreatest_pos.mp h
    have hd' : smallBlock n p (slot n p) (depth n 8 p) (lengthAt n p) :=
      Nat.findGreatest_spec hr hdigit
    rw [ht'] at hd'
    exact extra_of_digit hij hj hbad hp hp8 ht he hd'
  apply dvd_trans _ (dvd_prod_of_mem (rowTerm n) hm)
  rw [rowTerm,ht']
  exact pow_dvd_pow _ hk

theorem loss_dvd_rowLoss : loss n j ∣ rowLoss n :=
  deficit_dvd (row_funded hij hj hbad)

end Erdos699.Peaks.Eight.LiftDigit.Joint76
