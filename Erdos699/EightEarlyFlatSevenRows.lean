module

public import Erdos699.EightEarlyInterleave
public import Erdos699.EightAPBridge
public import Erdos699.EightEarlyFlatSevenPart0
public import Erdos699.EightEarlyFlatSevenPart1
public import Erdos699.EightEarlyFlatSevenPart2

/-!
# Combining estimates for a fixed midpoint
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FlatSeven
open Slots Nine Fourteen Grid

set_option Elab.async false
set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def added : List Cut := [
  ⟨838745,471457,304568,1593038⟩,
  ⟨914253,383563,247787,1521910⟩,
  ⟨629996,639901,413385,1675300⟩,
  ⟨661161,598104,386384,1645538⟩,
  ⟨650739,621020,401188,1666161⟩,
  ⟨606388,650139,419999,1672434⟩,
  ⟨653823,608365,393013,1653107⟩,
  ⟨730681,556626,359589,1636869⟩,
  ⟨784036,488092,315315,1583220⟩,
  ⟨820080,470093,303687,1581881⟩,
  ⟨757647,522200,337349,1610328⟩,
  ⟨751760,544050,351464,1633905⟩,
  ⟨787453,474901,306793,1568683⟩,
  ⟨570021,707186,456852,1693532⟩,
  ⟨681196,597555,386029,1656723⟩,
  ⟨711452,556626,359589,1625614⟩,
  ⟨704354,582562,376344,1652666⟩,
  ⟨691041,584541,377622,1647078⟩,
  ⟨770249,502944,324909,1594188⟩,
  ⟨733580,544505,351758,1623969⟩,
  ⟨761464,506734,327357,1593620⟩,
  ⟨781251,497048,321100,1592966⟩,
  ⟨803011,474400,306469,1577427⟩]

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
      by simp⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    · exact bound3_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound4_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound14_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound15_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound16_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound17_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound21_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound29_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound32_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound33_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound34_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound35_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound37_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound100_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound149_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound150_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound151_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound152_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound153_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound154_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound155_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound156_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
    · exact bound157_bound hn (ht 7) (ht 5) (ht 2) (hd 7) (hd 5) (hd 2) hap hne
  exact Interleave.table_valid (mid:=.seven) hn hn14 hu

end Erdos699.Peaks.Eight.FlatSeven
