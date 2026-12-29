module

public import Erdos699.EightHighPair23
public import Erdos699.EightHighPair27Real
public import Erdos699.EightHighPair27MidReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two estimates for 2 and 7 from the same factorial certificate

Move the inactive pole to 9 and interchange the two positive orders at
7 and 8. The resulting prices control different ranges of the level at 2.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Hk.HighPair
open Nine FourPoint
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2000000000
set_option Elab.async false

private theorem later : PairRank 2042 0 3896 4062 286 47119 137143 :=
  pairRank_of_later_floor (F:=100) Ord0162Rank23s42Floor.entropy (by decide)
    Ord0162Rank23s42Floor.all_powers (by decide) (by decide) (by decide +kernel) (by decide)

private theorem first : PairRank 2042 3896 4062 0 286 47119 137143 := by
  intro R A hR ha hw
  apply later hR ha
  intro s hs
  refine le_trans (Finset.prod_le_prod (fun p hp => ?_)) (hw s hs)
  apply Nat.pow_le_pow_right (hs p hp).1.pos
  let e := (Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 2)
  have he : ![2042*R,0*R,3896*R,4062*R] = ![2042*R,3896*R,4062*R,0*R] ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact Neighbors.best_permute _ _ _ e

open Next25.Rounded.HighPair27Real in
theorem price27 {n : ℕ} {w : Quad} (hn : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) :
    246430000000 ≤ pairPrice 6104 0 5938 286 16140 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_large (t:=1) (C₀:=24643) (A:=112500) (B:=137143)
    (m₀:=2042) (m₁:=3896) (m₂:=4062) (m₃:=0) (k:=286) (h:=16140) (r:=47236)
    (q:=q) (ρ:=r) (fun hR => first ((by decide : 47119 ≤ 47236).trans hR)) arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hn hin
  norm_num at hp
  exact hp

open Next25.Rounded.HighPair27MidReal in
theorem price27Mid {n : ℕ} {w : Quad} (hn : 2^1100000000 ≤ n)
    (hin : JointSlots.Input n w) :
    212020000000 ≤ pairPrice 5938 0 6104 286 16180 (levels n).a (levels n).b (levels n).d := by
  have hne (i : Fin 3) (j : Fin 4) : q i ≠ Arch.pole j := by
    fin_cases i <;> fin_cases j <;> norm_num [q,Arch.pole]
  have hside (i : Fin 3) (hi : i ≠ 2) (j : Fin 4) :
      Vertical.side (q i-Arch.pole j) =
        Vertical.side (Arch.q (![(0:Fin 3),1,0] i)-Arch.pole j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hi rfl).elim | norm_num [Vertical.side,q,Arch.q,Arch.pole]
  have hp := Pair.price_large (t:=1) (C₀:=21202) (A:=115941) (B:=137143)
    (m₀:=2042) (m₁:=4062) (m₂:=3896) (m₃:=0) (k:=286) (h:=16180) (r:=47119)
    (q:=q) (ρ:=r) (Neighbors.permute_rank first le_rfl) arch (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
    valid.rPos hne hside hn hin
  norm_num at hp
  exact hp

end Erdos699.Peaks.Eight.Hk.HighPair
