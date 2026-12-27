module

public import Erdos699.EightEarlyLaterRows
public import Erdos699.EightEarlyOnlyFourFirst
public import Erdos699.EightEarlyOnlyFourSecond

/-!
# Joint restrictions when the position for 2 is the midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OnlyFour
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨798245,521369,461736,1753457⟩,
  ⟨625954,604947,535754,1763294⟩,
  ⟨614173,624000,552628,1784791⟩,
  ⟨627994,599607,531025,1757195⟩,
  ⟨881782,460744,408045,1721362⟩]

def rows := Later.rows ++ added

theorem rows_hold {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hap : pos 3 + pos 7 = 2 * pos 2) (hne : pos 3 ≠ pos 7) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  have hn := large hij hj hbad
  have hu : Valid added (levels n).a (levels n).b (levels n).d := by
    have he (p : ℕ) (hp : p ∈ indices 8) : low 9 1000000 n p = low 8 1000000 n p := by
      unfold low levelAt top
      rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
    simp only [levels, Quad.pack, he 2 (by decide), he 3 (by decide), he 7 (by decide)]
    unfold Valid added
    refine List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      by simp⟩⟩⟩⟩⟩
    · exact bound29_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound33_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound38_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound41_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound47_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact Later.rows_hold hij hj hbad ht hd hap hne r h
  exact hu r h

end Erdos699.Peaks.Eight.OnlyFour
