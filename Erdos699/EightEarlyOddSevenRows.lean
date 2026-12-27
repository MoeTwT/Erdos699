module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyOddSevenPart0
public import Erdos699.EightEarlyOddSevenPart1

/-!
# Combining estimates for a fixed midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.OddSeven
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨758543,553572,357615,1649241⟩,
  ⟨838745,471457,304568,1593038⟩,
  ⟨625752,658703,425531,1694038⟩,
  ⟨634005,622143,401913,1657421⟩,
  ⟨656815,613339,396226,1660759⟩,
  ⟨557909,687251,443974,1682237⟩,
  ⟨601989,670247,432989,1692024⟩,
  ⟨629996,639901,413385,1675300⟩,
  ⟨661161,598104,386384,1645538⟩,
  ⟨650739,621020,401188,1666161⟩,
  ⟨659322,605908,391425,1653765⟩]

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
    · exact bound2_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound3_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound5_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound8_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound11_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound12_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound13_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound14_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound15_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound16_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound20_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
  exact Interleave.table_valid (mid:=.seven) hn hn14 hu

end Erdos699.Peaks.Eight.OddSeven
