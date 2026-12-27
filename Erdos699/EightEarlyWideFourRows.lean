module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyWideFourPart0
public import Erdos699.EightEarlyWideFourPart1
public import Erdos699.EightEarlyWideFourPart2

/-!
# Combining estimates for a fixed midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.WideFour
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨374468,809342,716771,1889540⟩,
  ⟨476562,742951,657973,1860569⟩,
  ⟨496296,704427,623856,1820590⟩,
  ⟨563176,686626,608091,1835991⟩,
  ⟨577319,653592,578836,1800662⟩,
  ⟨645367,607653,538151,1778928⟩,
  ⟨612244,646923,572929,1811644⟩,
  ⟨622568,616716,546178,1777230⟩,
  ⟨661710,589205,521813,1763466⟩,
  ⟨709677,557758,493962,1749551⟩,
  ⟨676328,574261,508578,1751916⟩,
  ⟨721010,545911,483470,1740539⟩,
  ⟨679999,559398,495415,1734045⟩,
  ⟨724215,533059,472088,1724961⟩,
  ⟨649999,594360,526379,1763406⟩,
  ⟨664220,581637,515110,1754575⟩,
  ⟨791208,497633,440715,1717067⟩,
  ⟨779332,511828,453286,1730158⟩,
  ⟨792109,481020,426002,1695339⟩,
  ⟨783756,482729,427515,1692591⟩,
  ⟨735632,520513,460977,1714815⟩,
  ⟨744034,515714,456728,1713901⟩,
  ⟨741548,518526,459218,1717264⟩,
  ⟨745689,512380,453775,1709808⟩]

def rows := Interleave.table .ordinary added

theorem rows_hold {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hap : pos 3 + pos 7 = 2 * pos 2) (hne : pos 3 ≠ pos 7) :
    ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n) := by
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
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_,
      by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · exact bound5_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound9_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound10_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound16_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound17_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound26_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound28_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound31_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound44_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound46_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound51_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound55_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound57_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound59_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound65_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound66_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound72_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound91_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound93_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound95_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound96_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound99_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound100_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
    · exact bound101_bound hn (ht 2) (ht 3) (ht 7) (hd 2) (hd 3) (hd 7) hap hne
  exact Interleave.table_valid (mid:=.ordinary) hn hn14 hu

end Erdos699.Peaks.Eight.WideFour
