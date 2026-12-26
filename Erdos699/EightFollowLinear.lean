module

public import Erdos699.EightEarlyCoincident
public import Erdos699.EightFollowPairsA
public import Erdos699.EightFollowPairsB

/-!
# Linear estimates for the two primes in separate positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Follow
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem pair2201 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 7 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 7 ≤ 895614 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1377 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 7 ≤ 786422 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1444 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 7 ≤ 742242 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1476 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 7 ≤ 687947 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1510 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 7 ≤ 645021 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1550 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 7 ≤ 615350 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1806 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 7 ≤ 577299 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1758 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 7 ≤ 564120 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1790 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 7 ≤ 540481 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1814 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 7 ≤ 524434 ∨
      34 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 48999000 := by
    have hr := bound1751 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  clear hn hn14
  omega

theorem pair0021 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 7 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 7 ≤ 939797 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1338 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 7 ≤ 895614 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1377 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 7 ≤ 868907 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1387 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 7 ≤ 840304 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1420 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 7 ≤ 786422 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1444 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 7 ≤ 752132 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1461 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 7 ≤ 742242 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1476 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 7 ≤ 727829 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1496 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 7 ≤ 707712 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1497 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 7 ≤ 687947 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1510 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  have h11 : low 9 1000000 n 7 ≤ 680141 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1540 hn hn14
    clear * - h10 hr
    omega
  rcases h11.symm with done|h11
  · exact done
  have h12 : low 9 1000000 n 7 ≤ 645021 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1550 hn hn14
    clear * - h11 hr
    omega
  rcases h12.symm with done|h12
  · exact done
  have h13 : low 9 1000000 n 7 ≤ 615350 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1806 hn hn14
    clear * - h12 hr
    omega
  rcases h13.symm with done|h13
  · exact done
  have h14 : low 9 1000000 n 7 ≤ 602939 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1798 hn hn14
    clear * - h13 hr
    omega
  rcases h14.symm with done|h14
  · exact done
  have h15 : low 9 1000000 n 7 ≤ 577299 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1758 hn hn14
    clear * - h14 hr
    omega
  rcases h15.symm with done|h15
  · exact done
  have h16 : low 9 1000000 n 7 ≤ 564120 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1790 hn hn14
    clear * - h15 hr
    omega
  rcases h16.symm with done|h16
  · exact done
  have h17 : low 9 1000000 n 7 ≤ 540481 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1814 hn hn14
    clear * - h16 hr
    omega
  rcases h17.symm with done|h17
  · exact done
  have h18 : low 9 1000000 n 7 ≤ 524434 ∨
      62 * low 9 1000000 n 7 + 49 * low 9 1000000 n 5 ≤ 81999000 := by
    have hr := bound1751 hn hn14
    clear * - h17 hr
    omega
  rcases h18.symm with done|h18
  · exact done
  clear hn hn14
  omega


end Erdos699.Peaks.Eight.Follow
