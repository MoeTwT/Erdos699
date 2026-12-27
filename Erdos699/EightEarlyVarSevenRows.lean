module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyVarSevenPart0

/-!
# Combining estimates for a fixed midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.VarSeven
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨564292,700078,452261,1686327⟩,
  ⟨628618,602637,389312,1611915⟩,
  ⟨604951,641071,414141,1634456⟩,
  ⟨529332,676251,436868,1640284⟩,
  ⟨668417,608124,392857,1631628⟩,
  ⟨757039,521781,337078,1581846⟩,
  ⟨846742,450212,290843,1569645⟩,
  ⟨574946,668715,431999,1673406⟩]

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
      by simp⟩⟩⟩⟩⟩⟩⟩⟩
    · exact bound98_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound151_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound164_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound207_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound243_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound268_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound296_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound299_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
  exact Interleave.table_valid (mid:=.seven) hn hn14 hu

end Erdos699.Peaks.Eight.VarSeven
