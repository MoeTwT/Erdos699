module

public import Erdos699.EightEarlyCoincident
public import Erdos699.EightTwinPairsA
public import Erdos699.EightTwinPairsB
public import Erdos699.EightTwinPairsC

/-!
# Linear estimates for the two primes in separate positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Twins
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem pair0120 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 3 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 3 ≤ 967294 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound1113 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 3 ≤ 954673 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound1101 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 3 ≤ 951649 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound1090 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 3 ≤ 924356 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound1087 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 3 ≤ 883225 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound1076 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 3 ≤ 835337 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound1015 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 3 ≤ 799725 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound997 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 3 ≤ 763476 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound932 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 3 ≤ 744730 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound907 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  have h10 : low 9 1000000 n 3 ≤ 701511 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound906 hn hn14
    clear * - h9 hr
    omega
  rcases h10.symm with done|h10
  · exact done
  have h11 : low 9 1000000 n 3 ≤ 674741 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound894 hn hn14
    clear * - h10 hr
    omega
  rcases h11.symm with done|h11
  · exact done
  have h12 : low 9 1000000 n 3 ≤ 652464 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound830 hn hn14
    clear * - h11 hr
    omega
  rcases h12.symm with done|h12
  · exact done
  have h13 : low 9 1000000 n 3 ≤ 646769 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound829 hn hn14
    clear * - h12 hr
    omega
  rcases h13.symm with done|h13
  · exact done
  have h14 : low 9 1000000 n 3 ≤ 624529 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound823 hn hn14
    clear * - h13 hr
    omega
  rcases h14.symm with done|h14
  · exact done
  have h15 : low 9 1000000 n 3 ≤ 585713 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound789 hn hn14
    clear * - h14 hr
    omega
  rcases h15.symm with done|h15
  · exact done
  have h16 : low 9 1000000 n 3 ≤ 576396 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound785 hn hn14
    clear * - h15 hr
    omega
  rcases h16.symm with done|h16
  · exact done
  have h17 : low 9 1000000 n 3 ≤ 537855 ∨
      61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 ≤ 78999000 := by
    have hr := bound778 hn hn14
    clear * - h16 hr
    omega
  rcases h17.symm with done|h17
  · exact done
  clear hn hn14
  omega

theorem pair1021 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 3 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 3 ≤ 967294 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1113 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 3 ≤ 954673 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1101 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 3 ≤ 924356 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1087 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 3 ≤ 883225 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1076 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 3 ≤ 820328 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1004 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 3 ≤ 763476 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound932 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 3 ≤ 701511 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound906 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 3 ≤ 652464 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound830 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 3 ≤ 585713 ∨
      47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound789 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  clear hn hn14
  omega

theorem pair1120 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 7 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 7 ≤ 957103 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1326 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 7 ≤ 935997 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1351 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 7 ≤ 895614 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1377 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 7 ≤ 860161 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1401 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 7 ≤ 786422 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1444 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 7 ≤ 742242 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1476 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 7 ≤ 687947 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1510 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 7 ≤ 642408 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1560 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 7 ≤ 589636 ∨
      47 * low 9 1000000 n 7 + 31 * low 9 1000000 n 5 ≤ 58999000 := by
    have hr := bound1618 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  clear hn hn14
  omega

theorem pair2012 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 3 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 3 ≤ 967294 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1113 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 3 ≤ 954673 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1101 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 3 ≤ 924356 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1087 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 3 ≤ 883225 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1076 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 3 ≤ 820328 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1004 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 3 ≤ 763476 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound932 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 3 ≤ 701511 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound906 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 3 ≤ 652464 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound830 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 3 ≤ 585713 ∨
      37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound789 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  clear hn hn14
  omega

theorem pair2210 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 7 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 7 ≤ 957103 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1326 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 7 ≤ 925206 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1367 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 7 ≤ 895614 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1377 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 7 ≤ 860161 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1401 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 7 ≤ 786422 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1444 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 7 ≤ 742242 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1476 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 7 ≤ 687947 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1510 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 7 ≤ 642408 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1560 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  have h9 : low 9 1000000 n 7 ≤ 589636 ∨
      37 * low 9 1000000 n 7 + 25 * low 9 1000000 n 5 ≤ 46999000 := by
    have hr := bound1618 hn hn14
    clear * - h8 hr
    omega
  rcases h9.symm with done|h9
  · exact done
  clear hn hn14
  omega

theorem pair2102 {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
  have hm := levels_max ((show 9 ≤ 14 by decide).trans hn14)
  simp only [Quad.LE, levels, Quad.pack] at hm
  have h0 : low 9 1000000 n 3 ≤ 1000000 := by omega
  have h1 : low 9 1000000 n 3 ≤ 924356 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound1087 hn hn14
    clear * - h0 hr
    omega
  rcases h1.symm with done|h1
  · exact done
  have h2 : low 9 1000000 n 3 ≤ 835337 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound1015 hn hn14
    clear * - h1 hr
    omega
  rcases h2.symm with done|h2
  · exact done
  have h3 : low 9 1000000 n 3 ≤ 763476 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound932 hn hn14
    clear * - h2 hr
    omega
  rcases h3.symm with done|h3
  · exact done
  have h4 : low 9 1000000 n 3 ≤ 701511 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound906 hn hn14
    clear * - h3 hr
    omega
  rcases h4.symm with done|h4
  · exact done
  have h5 : low 9 1000000 n 3 ≤ 652464 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound830 hn hn14
    clear * - h4 hr
    omega
  rcases h5.symm with done|h5
  · exact done
  have h6 : low 9 1000000 n 3 ≤ 591106 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound803 hn hn14
    clear * - h5 hr
    omega
  rcases h6.symm with done|h6
  · exact done
  have h7 : low 9 1000000 n 3 ≤ 576396 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound785 hn hn14
    clear * - h6 hr
    omega
  rcases h7.symm with done|h7
  · exact done
  have h8 : low 9 1000000 n 3 ≤ 537855 ∨
      39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 ≤ 54999000 := by
    have hr := bound778 hn hn14
    clear * - h7 hr
    omega
  rcases h8.symm with done|h8
  · exact done
  clear hn hn14
  omega


end Erdos699.Peaks.Eight.Twins
