module

public import Erdos699.EightEarlyMiddleSeed
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyLastFiveTree

/-!
# Asymmetric arithmetic progression bounds with middle prime 2

The two endpoint powers control the admissible size of the middle power.
Each estimate is valid in both orders of the endpoints.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.MiddleTwo
open Slots Nine Fourteen Grid
set_option Elab.async false

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨535519,866099,767036,2063619⟩,
  ⟨549618,725937,642905,1881850⟩,
  ⟨626760,669702,593103,1851628⟩]

def rows := (Grid.rowsA ++ Grid.LastSix.extraA) ++ added

theorem rows_hold {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hap : pos 3 + pos 7 = 2 * pos 2) (hne : pos 3 ≠ pos 7) :
    Valid rows (levels n).a (levels n).b (levels n).d := by
  have hn := large hij hj hbad
  have hn14 : 14 ≤ n := by clear hn; omega
  have hu : Valid added (levels n).a (levels n).b (levels n).d := by
    have he (p : ℕ) (hp : p ∈ indices 8) : low 9 1000000 n p = low 8 1000000 n p := by
      unfold low levelAt top
      rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
    simp only [levels, Quad.pack, he 2 (by decide), he 3 (by decide), he 7 (by decide)]
    unfold Valid added
    refine List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      by simp⟩⟩⟩
    · exact middle0_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact middle15_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact middle24_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact (List.mem_append.mp h).elim (Grid.validA hn hn14 r)
      (Grid.LastSix.validExtraA hn hn14 r)
  exact hu r h

end Erdos699.Peaks.Eight.MiddleTwo
