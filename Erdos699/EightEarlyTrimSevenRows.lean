module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyTrimSevenPart0
public import Erdos699.EightEarlyTrimSevenPart1

/-!
# Combining estimates for a fixed midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.TrimSeven
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨914253,383563,247787,1521910⟩,
  ⟨752209,518452,334928,1578134⟩,
  ⟨871784,463527,299445,1586491⟩,
  ⟨579832,647422,418244,1623928⟩,
  ⟨629996,562199,363188,1552277⟩,
  ⟨653234,553146,357340,1553372⟩,
  ⟨639072,578908,373983,1576282⟩,
  ⟨640809,580482,374999,1577848⟩,
  ⟨620981,599207,387096,1588947⟩,
  ⟨636127,555362,358772,1547907⟩,
  ⟨589470,621618,401574,1599309⟩]

def rows := Interleave.table .seven added

theorem rows_hold {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hap : pos 5 + pos 2 = 2 * pos 7) (hne : pos 5 ≠ pos 2) :
    ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n) := by
  have hn := large hij hj hbad
  have hn14 : 14 ≤ n := by clear hn; omega
  have hu : Valid added (levels n).d (levels n).c (levels n).a := by
    have he (p : ℕ) (hp : p ∈ indices 8) : low 9 1000000 n p = low 8 1000000 n p := by
      unfold low levelAt top
      rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
    simp only [levels, Quad.pack, he 7 (by decide), he 5 (by decide), he 2 (by decide)]
    unfold Valid added
    refine List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · exact bound4_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound269_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound292_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound310_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound311_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound312_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound314_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound315_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound316_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound317_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound318_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
  exact Interleave.table_valid (mid:=.seven) hn hn14 hu

end Erdos699.Peaks.Eight.TrimSeven
