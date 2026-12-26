module

public import Erdos699.EightEarlyMiddleRows
public import Erdos699.EightEarlyLaterFirst
public import Erdos699.EightEarlyLaterSecond

/-!
# Joint restrictions when the position for 2 is the midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Later
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨331914,863298,764556,1939621⟩,
  ⟨357615,860708,762261,1954057⟩,
  ⟨374468,809342,716771,1889540⟩,
  ⟨456431,789192,698926,1911250⟩,
  ⟨476562,742951,657973,1860569⟩,
  ⟨496296,704427,623856,1820590⟩,
  ⟨470588,932330,825692,2113473⟩,
  ⟨563176,686626,608091,1835991⟩,
  ⟨577319,653592,578836,1800662⟩,
  ⟨645367,607653,538151,1778928⟩,
  ⟨817337,490700,434575,1723309⟩,
  ⟨691042,579510,513227,1769721⟩,
  ⟨672456,589936,522460,1770936⟩,
  ⟨612244,646923,572929,1811644⟩,
  ⟨622568,616716,546178,1777230⟩,
  ⟨696682,563375,498937,1750308⟩,
  ⟨542521,697197,617453,1840256⟩,
  ⟨702640,545911,483470,1729313⟩]

def rows := MiddleTwo.rows ++ added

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
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · exact bound1_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound3_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound5_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound8_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound9_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound10_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound11_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound16_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound17_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound26_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound28_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound30_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound31_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound32_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound34_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound35_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound37_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound39_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact MiddleTwo.rows_hold hij hj hbad ht hd hap hne r h
  exact hu r h

end Erdos699.Peaks.Eight.Later
