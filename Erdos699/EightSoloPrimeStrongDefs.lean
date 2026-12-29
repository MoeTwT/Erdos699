module

public import Erdos699.EightGridMarks

/-!
# Strong marks and the cost of omitting the others

Each of the 36 labels costs at most 1997 units on the millionth-power
scale. The same product pays for all omissions at once.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Solo
open Finset

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1000000000

def strongMarks (n j t : ℕ) :=
  (marks n j t).filter fun s => n^1997 < (Nat.gcd (n-t) (j-s))^1000000

def weakFactor (n j t s : ℕ) :=
  let g := Nat.gcd (n-t) (j-s)
  if g^1000000 ≤ n^1997 then g else 1

def strongLoss (n j : ℕ) := ∏ t ∈ range 8, ∏ s ∈ range (t+1), weakFactor n j t s

variable {n j t s : ℕ}

theorem strongLoss_pos (hn : 8 ≤ n) : 0 < strongLoss n j := by
  apply prod_pos
  intro t ht
  have := mem_range.mp ht
  apply prod_pos
  intro s _
  unfold weakFactor
  dsimp only
  split
  · exact Nat.gcd_pos_of_pos_left _ (by omega)
  exact Nat.zero_lt_one

theorem weak_dvd (ht : t < 8) (hs : s ≤ t)
    (hg : (Nat.gcd (n-t) (j-s))^1000000 ≤ n^1997) :
    Nat.gcd (n-t) (j-s) ∣ strongLoss n j := by
  have he : Nat.gcd (n-t) (j-s) = weakFactor n j t s := (ite_eq_left hg).symm
  rw [he]
  exact (dvd_prod_of_mem (weakFactor n j t) (mem_range.mpr (Nat.lt_succ_of_le hs))).trans
    (dvd_prod_of_mem (fun t => ∏ s ∈ range (t+1), weakFactor n j t s) (mem_range.mpr ht))

theorem strongLoss_le (hn : 0 < n) : strongLoss n j ^ 1000000 ≤ n^71892 := by
  have hb (t s : ℕ) : weakFactor n j t s ^ 1000000 ≤ n^1997 := by
    unfold weakFactor
    dsimp only
    split
    · assumption
    rw [one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hn.ne')
  unfold strongLoss
  simp_rw [← prod_pow]
  refine le_trans (prod_le_prod (s:=range 8)
    (g:=fun t => ∏ _s ∈ range (t+1), n^1997)
    fun t _ => prod_le_prod fun s _ => hb t s) ?_
  simp only [prod_const,card_range]
  rw [prod_pow_eq_pow_sum,show ∑ t ∈ range 8, (t+1) = 36 by decide +kernel,← pow_mul]

end Erdos699.Peaks.Eight.Solo
