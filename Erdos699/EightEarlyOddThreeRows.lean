module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyOddThreePart0

/-!
# Combining estimates for a fixed midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OddThree
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨619486,675821,582120,1876825⟩,
  ⟨660401,677229,583333,1907046⟩,
  ⟨664174,663408,571428,1893725⟩]

def rows := Interleave.table .three added

theorem rows_hold {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hap : pos 5 + pos 2 = 2 * pos 3) (hne : pos 5 ≠ pos 2) :
    ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n) := by
  have hn := large hij hj hbad
  have hn14 : 14 ≤ n := by clear hn; omega
  have hu : Valid added (levels n).b (levels n).c (levels n).a := by
    have he (p : ℕ) (hp : p ∈ indices 8) : low 9 1000000 n p = low 8 1000000 n p := by
      unfold low levelAt top
      rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
    simp only [levels, Quad.pack, he 3 (by decide), he 5 (by decide), he 2 (by decide)]
    unfold Valid added
    refine List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      by simp⟩⟩⟩
    · exact bound5_bound hn (ht 3) (ht 5) (ht 2) (hd 3) (hd 5) (hd 2) hap hne
    · exact bound8_bound hn (ht 3) (ht 5) (ht 2) (hd 3) (hd 5) (hd 2) hap hne
    · exact bound9_bound hn (ht 3) (ht 5) (ht 2) (hd 3) (hd 5) (hd 2) hap hne
  exact Interleave.table_valid (mid:=.three) hn hn14 hu

end Erdos699.Peaks.Eight.OddThree
