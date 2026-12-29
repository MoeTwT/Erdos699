module

public import Erdos699.EightJetChoice

/-!
# A degree inequality with four unbounded row orders

For the occupied rows 0, 1, 2 and 5 assume the orders 65, 51, 41 and 22.
The other four orders are arbitrary natural numbers. Any violation of the
claimed degree bound can be moved to the single degree-177 test, by adding
an underfilled row or removing an overloaded row. Each move decreases the
distance to the target by one while preserving the degree defect.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Seven
open Finset RowMove

set_option Elab.async false
set_option maxHeartbeats 46000

variable {K : Type} [Field K] [CharZero K]

private theorem up_ineq {d e x y m : ℕ} (hd : d ≤ x+51)
    (he : e = d+1) (h : y+m = x+(m+1)) : e ≤ y+51 := by omega

private theorem down_ineq {d e x y m : ℕ} (hd : d ≤ x+51)
    (he : d = e+1) (h : y+m = x+(m-1)) : e ≤ y+51 := by omega

def bad (K : Type) [Field K] (r : Fin 8 → ℕ) : Prop :=
  ∃ F : Plane K, F ≠ 0 ∧ F.totalDegree ≤ load r + 51 ∧
    ∀ i, F ∈ pointIdeal (points K i) ^ r (row i)

theorem force_core (r : Fin 8 → ℕ) (hr : ∀ i ∉ free, r i = core i)
    (bad0 : bad K r) : False := by
  generalize hg : distance r = n
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    obtain ⟨F,hf,hd,hm⟩ := bad0
    rcases adjust r hr with h | ⟨t,ht,hlt⟩ | ⟨t,ht,hlt,htop⟩
    · subst r
      rw [show load core = 126 by decide +kernel] at hd
      exact hf (zero177 (K:=K) (F:=F) hd hm)
    · rw [hg] at hlt
      obtain ⟨G,hG,hdeg,hjet⟩ := raise (K:=K) (F:=F) (r:=r) t hf hm
      obtain ⟨hload,_,hocc⟩ := move r t ht (r t+1) hr
      exact ih _ hlt (updateRow r t (r t+1)) hocc ⟨G,hG,up_ineq hd hdeg hload,hjet⟩ rfl
    · rw [hg] at hlt
      obtain ⟨G,hG,hdeg,hjet⟩ := lower (K:=K) (F:=F) (r:=r) t hf hm (hd.trans_lt htop)
      obtain ⟨hload,_,hocc⟩ := move r t ht (r t-1) hr
      exact ih _ hlt (updateRow r t (r t-1)) hocc ⟨G,hG,down_ineq hd hdeg hload,hjet⟩ rfl

end Erdos699.JetCover.Grid.Seven
